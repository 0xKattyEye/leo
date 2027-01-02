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

//! The CEI analysis pass.
//!
//! Two independent sub-analyses share this module:
//!
//! - [`ordering`]: within a single finalize execution path, mutable-state
//!   reads and writes must precede any `Final::run()` interactions.
//! - [`cross_layer_taint`]: values produced in the proof-time transition
//!   body from external calls may be stale by finalize time.

pub(crate) mod cross_layer_taint;
pub(crate) mod ordering;

use crate::Pass;

use leo_ast::UnitVisitor;
use leo_errors::Result;
use leo_span::Symbol;

use indexmap::IndexMap;

pub struct CeiAnalyzing;

impl Pass for CeiAnalyzing {
    type Input = ();
    type Output = ();

    const NAME: &str = "CeiAnalyzing";

    fn do_pass(_input: Self::Input, state: &mut crate::CompilerState) -> Result<Self::Output> {
        // Phase 1: CEI ordering (reads/writes vs. interactions in finalize).
        ordering::run(state);

        // Phase 2: Cross-layer taint (proof-time staleness reaching finalize).
        let ast = std::mem::take(&mut state.ast);
        let mut taint_visitor = cross_layer_taint::CrossLayerTaintVisitor {
            state,
            current_program: Symbol::intern(""),
            taint_map: IndexMap::new(),
            in_transition: false,
            implicit_taint: cross_layer_taint::TaintInfo::default(),
        };
        ast.visit(|program| taint_visitor.visit_program(program), |_library| {});
        taint_visitor.state.handler.last_err()?;
        taint_visitor.state.ast = ast;

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CheckInterfaces, CompilerState, Disambiguate, GlobalItemsCollection, GlobalVarsCollection, NameValidation,
        PathResolution, TypeChecking, TypeCheckingInput,
    };
    use leo_ast::{Ast, NetworkName, NodeBuilder, Program, Stub};
    use leo_errors::{BufferEmitter, Handler};
    use leo_span::{Symbol, create_session_if_not_set_then, source_map::FileName};
    use std::rc::Rc;

    fn run_cei_warnings(dep_leo: &str, main_leo: &str) -> String {
        let emitter = BufferEmitter::new();
        let handler = Handler::new(emitter.clone());
        let node_builder = Rc::new(NodeBuilder::default());
        let types = Rc::new(leo_ast::TypeInterner::new());

        let mut dep_state = CompilerState {
            handler: handler.clone(),
            node_builder: node_builder.clone(),
            types: types.clone(),
            network: NetworkName::TestnetV0,
            ..Default::default()
        };
        let sf0 =
            leo_span::with_session_globals(|s| s.source_map.new_source(dep_leo, FileName::Custom("dep.leo".into())));
        let dep_prog = leo_parser::parse_program(
            handler.clone(),
            &dep_state.node_builder,
            &dep_state.types,
            &sf0,
            &[],
            dep_state.network,
        )
        .expect("dep parse should succeed");
        let dep_sym: Symbol = dep_prog.program_scopes.values().next().unwrap().program_id.as_symbol();
        dep_state.ast = Ast::Program(dep_prog);
        NameValidation::do_pass((), &mut dep_state).unwrap();
        GlobalVarsCollection::do_pass((), &mut dep_state).unwrap();
        PathResolution::do_pass((), &mut dep_state).unwrap();
        GlobalItemsCollection::do_pass((), &mut dep_state).unwrap();
        let dep_prog = match dep_state.ast {
            Ast::Program(p) => p,
            _ => unreachable!(),
        };

        let mut state = CompilerState {
            handler: handler.clone(),
            node_builder,
            types,
            network: NetworkName::TestnetV0,
            ..Default::default()
        };
        let sf1 =
            leo_span::with_session_globals(|s| s.source_map.new_source(main_leo, FileName::Custom("main.leo".into())));
        let mut main_prog: Program =
            leo_parser::parse_program(handler.clone(), &state.node_builder, &state.types, &sf1, &[], state.network)
                .expect("main parse should succeed");
        main_prog.stubs.insert(dep_sym, Stub::FromLeo { program: dep_prog, parents: Default::default() });
        let main_sym = main_prog.program_scopes.values().next().unwrap().program_id.as_symbol();
        state.ast = Ast::Program(main_prog);

        NameValidation::do_pass((), &mut state).unwrap();
        GlobalVarsCollection::do_pass((), &mut state).unwrap();
        state.symbol_table.add_import(main_sym, dep_sym);
        PathResolution::do_pass((), &mut state).unwrap();
        GlobalItemsCollection::do_pass((), &mut state).unwrap();
        CheckInterfaces::do_pass((), &mut state).unwrap();
        TypeChecking::do_pass(TypeCheckingInput::new(state.network), &mut state).unwrap();
        Disambiguate::do_pass((), &mut state).unwrap();
        CeiAnalyzing::do_pass((), &mut state).unwrap();

        emitter.extract_warnings().to_string()
    }

    #[test]
    fn compound_assignment_propagates_cross_layer_taint() {
        create_session_if_not_set_then(|_| {
            let dep = r#"program dep.aleo {
    mapping m: u64 => u64;
    fn pair(x: u64, y: u64) -> (u64, Final) {
        let f: Final = final { Mapping::set(m, 0u64, x); assert_eq(x, y); };
        return (x + 1u64, f);
    }
    @noupgrade
    constructor() {}
}
"#;
            let cases = [
                (
                    "array element assignment",
                    r#"import dep.aleo;
program test.aleo {
    fn main(x: u64) -> Final {
        let arr = [0u64, 0u64];
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        arr[0u32] = v;
        return final { assert_eq(arr[0u32], 1u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
                (
                    "nested struct field assignment",
                    r#"import dep.aleo;
struct Inner { v: u64 }
struct Outer { inner: Inner }
program test.aleo {
    fn main(x: u64) -> Final {
        let o = Outer { inner: Inner { v: 0u64 } };
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        o.inner.v = v;
        return final { assert_eq(o.inner.v, 1u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
                (
                    "tuple element assignment",
                    r#"import dep.aleo;
program test.aleo {
    fn main(x: u64) -> Final {
        let t = (0u64, 1u64);
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        t.0 = v;
        return final { assert_eq(t.0, 1u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
                (
                    "conditional compound assignment",
                    r#"import dep.aleo;
program test.aleo {
    fn main(x: u64, flag: bool) -> Final {
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        let arr = [0u64, 0u64];
        if flag {
            arr[0u32] = v;
        }
        return final { assert_eq(arr[0u32], 1u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
                (
                    "tainted array index assignment",
                    r#"import dep.aleo;
program test.aleo {
    fn main(x: u64) -> Final {
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        let arr = [0u64, 0u64];
        arr[v as u32] = 99u64;
        return final { assert_eq(arr[0u32], 99u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
                (
                    "tainted loop bound propagates taint to body writes",
                    r#"import dep.aleo;
program test.aleo {
    fn main(x: u64) -> Final {
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        let acc = 0u64;
        for i in 0u64..(v & 3u64) {
            acc = acc + 1u64;
        }
        return final { assert_eq(acc, 0u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#,
                ),
            ];

            for (name, src) in cases {
                let warnings = run_cei_warnings(dep, src);
                assert!(warnings.contains("WCEI03713004"), "expected WCEI03713004 for `{name}`, got:\n{warnings}");
            }
        });
    }

    #[test]
    fn clean_compound_write_preserves_existing_taint_while_full_clean_overwrite_clears() {
        create_session_if_not_set_then(|_| {
            let dep = r#"program dep.aleo {
    mapping m: u64 => u64;
    fn pair(x: u64, y: u64) -> (u64, Final) {
        let f: Final = final { Mapping::set(m, 0u64, x); assert_eq(x, y); };
        return (x + 1u64, f);
    }
    @noupgrade
    constructor() {}
}
"#;
            // Clean write to another field must NOT erase taint from `b.v`.
            let preserve_src = r#"import dep.aleo;
struct Pair { v: u64, other: u64 }
program test.aleo {
    fn main(x: u64) -> Final {
        let b = Pair { v: 0u64, other: 0u64 };
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        b.v = v;
        b.other = 42u64;
        return final { assert_eq(b.v, 1u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#;
            let warnings = run_cei_warnings(dep, preserve_src);
            assert!(warnings.contains("WCEI03713004"), "expected taint preserved, got:\n{warnings}");

            // Full clean reassignment of `b` MUST still clear taint.
            let overwrite_src = r#"import dep.aleo;
struct Pair { v: u64, other: u64 }
program test.aleo {
    fn main(x: u64) -> Final {
        let b = Pair { v: 0u64, other: 0u64 };
        let (v, f): (u64, Final) = dep.aleo::pair(x, x);
        b.v = v;
        b = Pair { v: 10u64, other: 20u64 };
        return final { assert_eq(b.v, 10u64); f.run(); };
    }
    @noupgrade
    constructor() {}
}
"#;
            let warnings = run_cei_warnings(dep, overwrite_src);
            assert!(!warnings.contains("WCEI03713004"), "expected taint cleared on full overwrite, got:\n{warnings}");
        });
    }
}
