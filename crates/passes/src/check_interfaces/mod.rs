// Copyright (C) 2019-2026 Provable Inc.
// This file is part of the Leo library.

// The Leo library is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// The Leo library is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU General Public License for more details.

// You should have received a copy of the GNU General Public License
// along with the Leo library. If not, see <https://www.gnu.org/licenses/>.

mod visitor;
use visitor::*;

use crate::{CompilerState, Pass};

use leo_ast::{Ast, UnitVisitor};
use leo_errors::Result;

/// A pass to validate interface inheritance soundness.
///
/// Validates:
/// 1. Interface-to-interface inheritance has no conflicting members
/// 2. Programs implement all required interface members
/// 3. Signature matching is exact
pub struct CheckInterfaces;

impl Pass for CheckInterfaces {
    type Input = ();
    type Output = ();

    const NAME: &'static str = "CheckInterfaces";

    fn do_pass(_: Self::Input, state: &mut CompilerState) -> Result<Self::Output> {
        let ast = std::mem::take(&mut state.ast);

        let mut visitor = CheckInterfacesVisitor::new(state);

        match &ast {
            Ast::Program(program) => visitor.visit_program(program),
            Ast::Library(library) => visitor.visit_library(library),
        }

        visitor.state.handler.last_err()?;
        visitor.state.ast = ast;

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CheckInterfaces, GlobalItemsCollection, GlobalVarsCollection, NameValidation, PathResolution, TypeChecking,
        TypeCheckingInput,
    };
    use leo_ast::{NetworkName, NodeBuilder};
    use leo_errors::{BufferEmitter, Handler};
    use leo_span::{create_session_if_not_set_then, source_map::FileName};
    use std::rc::Rc;

    fn run_check_interfaces(source: &str, modules: &[(&str, &str)]) -> std::result::Result<(), String> {
        let emitter = BufferEmitter::new();
        let handler = Handler::new(emitter.clone());
        let node_builder = Rc::new(NodeBuilder::default());
        let mut state = CompilerState {
            handler: handler.clone(),
            node_builder: node_builder.clone(),
            types: Rc::new(leo_ast::TypeInterner::new()),
            network: NetworkName::TestnetV0,
            ..Default::default()
        };

        let source_file = leo_span::with_session_globals(|s| {
            s.source_map.new_source(source, FileName::Real(std::path::PathBuf::from("/test/src/main.leo")))
        });
        let module_files: Vec<Rc<leo_span::source_map::SourceFile>> = modules
            .iter()
            .map(|(src, name)| {
                leo_span::with_session_globals(|s| {
                    s.source_map
                        .new_source(src, FileName::Real(std::path::PathBuf::from(format!("/test/src/{name}.leo"))))
                })
            })
            .collect();

        let program = leo_parser::parse_program(
            handler.clone(),
            &node_builder,
            &state.types,
            &source_file,
            &module_files,
            state.network,
        )
        .map_err(|e| e.to_string())?;
        state.ast = Ast::Program(program);

        let fmt_err = |e: leo_errors::LeoError| format!("{e}\n{}", emitter.extract_errs());
        NameValidation::do_pass((), &mut state).map_err(fmt_err)?;
        GlobalVarsCollection::do_pass((), &mut state).map_err(fmt_err)?;
        PathResolution::do_pass((), &mut state).map_err(fmt_err)?;
        GlobalItemsCollection::do_pass((), &mut state).map_err(fmt_err)?;
        TypeChecking::do_pass(TypeCheckingInput::new(state.network), &mut state).map_err(fmt_err)?;
        CheckInterfaces::do_pass((), &mut state).map_err(fmt_err)?;
        Ok(())
    }

    #[test]
    fn rejects_variant_mismatch_in_interface_inheritance() {
        create_session_if_not_set_then(|_| {
            let src = r#"interface Parent {
    fn foo() -> u8;
}
interface Child : Parent {
    view fn foo() -> u8;
}
program test.aleo : Child {
    fn entry() -> u8 {
        return 1u8;
    }
    mapping m: u8 => u8;
    view fn foo() -> u8 {
        return m.get_or_use(0u8, 0u8);
    }
    @noupgrade
    constructor() {}
}
"#;
            let err = run_check_interfaces(src, &[]).expect_err("variant mismatch should be rejected");
            assert!(err.contains("ECHI"), "expected ECHI error, got: {err}");
            assert!(err.contains("conflicting definition for `foo`"), "unexpected error: {err}");
        });
    }

    #[test]
    fn validates_submodule_interfaces_cycles_duplicates_owner_and_conflicts() {
        create_session_if_not_set_then(|_| {
            let base = "program test.aleo {\n    fn entry() -> u32 { return 1u32; }\n    @noupgrade\n    constructor() {}\n}\n";

            // Cyclic inheritance inside a submodule.
            let err = run_check_interfaces(base, &[("interface A : B {}\ninterface B : A {}\n", "m.leo")])
                .expect_err("submodule cycle should be rejected");
            assert!(err.contains("cyclic interface inheritance"), "unexpected error: {err}");

            // Duplicate member inside a submodule interface.
            let err = run_check_interfaces(base, &[("interface Dup { fn foo() -> u32; fn foo() -> u8; }\n", "m.leo")])
                .expect_err("submodule duplicate member should be rejected");
            assert!(err.contains("more than once"), "unexpected error: {err}");

            // Record prototype with non-address owner inside a submodule.
            let err = run_check_interfaces(base, &[("interface Bad { record R { owner: u8, .. } }\n", "m.leo")])
                .expect_err("submodule invalid record prototype owner should be rejected");
            assert!(err.contains("`owner`"), "unexpected error: {err}");

            // Conflicting multiple inheritance inside a submodule.
            let err = run_check_interfaces(
                base,
                &[(
                    "interface A { fn f() -> u32; }\ninterface B { fn f() -> bool; }\ninterface C : A + B {}\n",
                    "m.leo",
                )],
            )
            .expect_err("submodule inheritance conflict should be rejected");
            assert!(err.contains("conflicting definition for `f`"), "unexpected error: {err}");
        });
    }

    #[test]
    fn deep_conflicting_interface_hierarchy_emits_single_error_without_exponential_blowup() {
        create_session_if_not_set_then(|_| {
            let mut src = String::new();
            let depth = 30usize;
            for i in 0..depth {
                if i == 0 {
                    src.push_str("interface I0 { fn f() -> u32; }\n");
                } else if i == 1 {
                    src.push_str("interface I1 : I0 { fn f() -> bool; }\n");
                } else {
                    src.push_str(&format!("interface I{i} : I{} {{}}\n", i - 1));
                }
            }
            src.push_str("program test.aleo {\n    fn entry() -> u32 { return 1u32; }\n    @noupgrade\n    constructor() {}\n}\n");

            let err = run_check_interfaces(&src, &[]).expect_err("deep hierarchy conflict should be rejected");
            let occurrences = err.matches("ECHI03712001").count();
            assert_eq!(occurrences, 1, "expected exactly 1 conflict diagnostic, got {occurrences}:\n{err}");
        });
    }
}
