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

use super::OptionLoweringVisitor;
use crate::common::{items_at_path, library_composites, program_composites};
use leo_ast::{
    AleoProgram, AstReconstructor, AstVisitor, Block, CastExpression, Composite, ConstParameter, Expression, Function,
    FunctionStub, Input, Interface, Intrinsic, IntrinsicExpression, Library, Literal, LiteralVariant, Location, Module,
    OptionalType, Output, Program, ProgramScope, Statement, Stub, TypeKind, UnitReconstructor, UnitVisitor,
};

/// Read-only, short-circuiting scanner that detects whether a program (including its modules,
/// interfaces, and imported stubs) contains any `T?` optional type, `none` literal, or
/// `OptionalUnwrap`/`OptionalUnwrapOr` intrinsic.
struct OptionalPresenceChecker {
    found: bool,
}

impl AstVisitor for OptionalPresenceChecker {
    type AdditionalInput = ();
    type Output = ();

    fn visit_type(&mut self, input: &TypeKind) {
        if self.found {
            return;
        }
        match input {
            TypeKind::Optional(_) => {
                self.found = true;
            }
            TypeKind::Array(array_type) => self.visit_array_type(array_type),
            TypeKind::Composite(composite_type) => self.visit_composite_type(composite_type),
            TypeKind::Future(future_type) => self.visit_future_type(future_type),
            TypeKind::Mapping(mapping_type) => self.visit_mapping_type(mapping_type),
            TypeKind::Tuple(tuple_type) => self.visit_tuple_type(tuple_type),
            TypeKind::Vector(vector_type) => self.visit_vector_type(vector_type),
            _ => {}
        }
    }

    fn visit_optional_type(&mut self, _input: &OptionalType) {
        self.found = true;
    }

    fn visit_cast(&mut self, input: &CastExpression, additional: &Self::AdditionalInput) -> Self::Output {
        if self.found {
            return;
        }
        self.visit_type(input.type_.kind());
        self.visit_expression(&input.expression, additional);
    }

    fn visit_literal(&mut self, input: &Literal, _additional: &Self::AdditionalInput) -> Self::Output {
        if matches!(input.variant, LiteralVariant::None) {
            self.found = true;
        }
    }

    fn visit_intrinsic(&mut self, input: &IntrinsicExpression, additional: &Self::AdditionalInput) -> Self::Output {
        if self.found {
            return;
        }
        if matches!(
            Intrinsic::from_symbol(input.name, &input.type_parameters),
            Some(Intrinsic::OptionalUnwrap | Intrinsic::OptionalUnwrapOr)
        ) {
            self.found = true;
            return;
        }
        for (ty, _) in &input.type_parameters {
            self.visit_type(ty);
            if self.found {
                return;
            }
        }
        for (_, ty, _) in &input.input_types {
            self.visit_type(ty);
            if self.found {
                return;
            }
        }
        for (_, ty, _) in &input.return_types {
            self.visit_type(ty);
            if self.found {
                return;
            }
        }
        for arg in &input.arguments {
            self.visit_expression(arg, additional);
            if self.found {
                return;
            }
        }
    }

    fn visit_block(&mut self, input: &Block) {
        if self.found {
            return;
        }
        for stmt in &input.statements {
            self.visit_statement(stmt);
            if self.found {
                return;
            }
        }
    }

    fn visit_expression(&mut self, input: &Expression, additional: &Self::AdditionalInput) -> Self::Output {
        if self.found {
            return;
        }
        match input {
            Expression::Array(array) => self.visit_array(array, additional),
            Expression::ArrayAccess(access) => self.visit_array_access(access, additional),
            Expression::Async(async_) => self.visit_async(async_, additional),
            Expression::Binary(binary) => self.visit_binary(binary, additional),
            Expression::Call(call) => self.visit_call(call, additional),
            Expression::DynamicOp(op) => self.visit_dynamic_op(op, additional),
            Expression::Cast(cast) => self.visit_cast(cast, additional),
            Expression::Composite(composite_) => self.visit_composite_init(composite_, additional),
            Expression::Err(_) => {}
            Expression::Path(path) => self.visit_path(path, additional),
            Expression::Literal(literal) => self.visit_literal(literal, additional),
            Expression::MemberAccess(access) => self.visit_member_access(access, additional),
            Expression::Repeat(repeat) => self.visit_repeat(repeat, additional),
            Expression::Ternary(ternary) => self.visit_ternary(ternary, additional),
            Expression::Tuple(tuple) => self.visit_tuple(tuple, additional),
            Expression::TupleAccess(access) => self.visit_tuple_access(access, additional),
            Expression::Unary(unary) => self.visit_unary(unary, additional),
            Expression::Unit(unit) => self.visit_unit(unit, additional),
            Expression::Intrinsic(intr) => self.visit_intrinsic(intr, additional),
        }
    }
}

impl UnitVisitor for OptionalPresenceChecker {
    fn visit_program(&mut self, input: &Program) {
        if self.found {
            return;
        }
        for scope in input.program_scopes.values() {
            self.visit_program_scope(scope);
            if self.found {
                return;
            }
        }
        for module in input.modules.values() {
            self.visit_module(module);
            if self.found {
                return;
            }
        }
        for stub in input.stubs.values() {
            self.visit_stub(stub);
            if self.found {
                return;
            }
        }
    }

    fn visit_stub(&mut self, input: &Stub) {
        if self.found {
            return;
        }
        match input {
            Stub::FromLeo { program, .. } => self.visit_program(program),
            Stub::FromAleo { program, .. } => self.visit_aleo_program(program),
            Stub::FromLibrary { library, .. } => self.visit_library(library),
        }
    }

    fn visit_aleo_program(&mut self, input: &AleoProgram) {
        if self.found {
            return;
        }
        for (_, c) in &input.consts {
            self.visit_const(c);
            if self.found {
                return;
            }
        }
        for (_, c) in &input.composites {
            self.visit_composite(c);
            if self.found {
                return;
            }
        }
        for (_, m) in &input.mappings {
            self.visit_mapping(m);
            if self.found {
                return;
            }
        }
        for (_, f) in &input.functions {
            self.visit_function_stub(f);
            if self.found {
                return;
            }
        }
    }

    fn visit_function_stub(&mut self, input: &FunctionStub) {
        if self.found {
            return;
        }
        for param in &input.input {
            self.visit_type(param.type_.kind());
            if self.found {
                return;
            }
        }
        for output in &input.output {
            self.visit_type(output.type_.kind());
            if self.found {
                return;
            }
        }
        self.visit_type(&input.output_type);
    }

    fn visit_library(&mut self, input: &Library) {
        if self.found {
            return;
        }
        for (_, i) in &input.interfaces {
            self.visit_interface(i);
            if self.found {
                return;
            }
        }
        for (_, c) in &input.consts {
            self.visit_const(c);
            if self.found {
                return;
            }
        }
        for (_, s) in &input.structs {
            self.visit_composite(s);
            if self.found {
                return;
            }
        }
        for (_, f) in &input.functions {
            self.visit_function(f);
            if self.found {
                return;
            }
        }
        for m in input.modules.values() {
            self.visit_module(m);
            if self.found {
                return;
            }
        }
        for stub in input.stubs.values() {
            self.visit_stub(stub);
            if self.found {
                return;
            }
        }
    }

    fn visit_program_scope(&mut self, input: &ProgramScope) {
        if self.found {
            return;
        }
        for (_, c) in &input.consts {
            self.visit_const(c);
            if self.found {
                return;
            }
        }
        for (_, c) in &input.composites {
            self.visit_composite(c);
            if self.found {
                return;
            }
        }
        for (_, i) in &input.interfaces {
            self.visit_interface(i);
            if self.found {
                return;
            }
        }
        for (_, m) in &input.mappings {
            self.visit_mapping(m);
            if self.found {
                return;
            }
        }
        for (_, s) in &input.storage_variables {
            self.visit_storage_variable(s);
            if self.found {
                return;
            }
        }
        for (_, f) in &input.functions {
            self.visit_function(f);
            if self.found {
                return;
            }
        }
        if let Some(c) = input.constructor.as_ref() {
            self.visit_constructor(c);
        }
    }

    fn visit_module(&mut self, input: &Module) {
        if self.found {
            return;
        }
        for (_, c) in &input.consts {
            self.visit_const(c);
            if self.found {
                return;
            }
        }
        for (_, c) in &input.composites {
            self.visit_composite(c);
            if self.found {
                return;
            }
        }
        for (_, i) in &input.interfaces {
            self.visit_interface(i);
            if self.found {
                return;
            }
        }
        for (_, f) in &input.functions {
            self.visit_function(f);
            if self.found {
                return;
            }
        }
    }

    fn visit_composite(&mut self, input: &Composite) {
        if self.found {
            return;
        }
        for param in &input.const_parameters {
            self.visit_type(param.type_.kind());
            if self.found {
                return;
            }
        }
        for member in &input.members {
            self.visit_type(member.type_.kind());
            if self.found {
                return;
            }
        }
    }

    fn visit_function(&mut self, input: &Function) {
        if self.found {
            return;
        }
        for param in &input.const_parameters {
            self.visit_type(param.type_.kind());
            if self.found {
                return;
            }
        }
        for param in &input.input {
            self.visit_type(param.type_.kind());
            if self.found {
                return;
            }
        }
        for output in &input.output {
            self.visit_type(output.type_.kind());
            if self.found {
                return;
            }
        }
        self.visit_type(&input.output_type);
        if self.found {
            return;
        }
        self.visit_block(&input.block);
    }

    fn visit_interface(&mut self, input: &Interface) {
        if self.found {
            return;
        }
        for (_, f) in &input.functions {
            self.visit_function_prototype(f);
            if self.found {
                return;
            }
        }
        for (_, r) in &input.records {
            self.visit_record_prototype(r);
            if self.found {
                return;
            }
        }
        for m in &input.mappings {
            self.visit_mapping_prototype(m);
            if self.found {
                return;
            }
        }
        for s in &input.storages {
            self.visit_storage_variable_prototype(s);
            if self.found {
                return;
            }
        }
    }
}

/// Returns `true` if any optional type (`T?`), `none` literal, or optional unwrap intrinsic
/// appears anywhere in `program` (including submodules, interfaces, and stubs).
pub(super) fn program_contains_optional(program: &Program) -> bool {
    let mut checker = OptionalPresenceChecker { found: false };
    checker.visit_program(program);
    checker.found
}

impl OptionLoweringVisitor<'_> {
    /// Phase 1 (collect): walk the entire AST rooted at `input` and pre-populate
    /// `self.composites` with every composite encountered, keyed by its owning unit
    /// (program scope, library, or Aleo program) and its full path within that unit.
    ///
    /// Registering every composite up front ensures that any later call to `wrap_none`
    /// can synthesize a zero value for any struct referenced by the program, even when
    /// that struct lives in a different unit (a library or an imported Aleo program).
    ///
    /// This call also inserts wrapper structs for any `Optional<T>` types appearing
    /// inside struct member types; those wrappers are keyed to the unit containing
    /// the struct.
    pub fn collect_composites_from_program(&mut self, input: &Program) {
        for (loc, c) in program_composites(input) {
            self.collect_composite(loc, c);
        }
        for (_, stub) in &input.stubs {
            self.collect_composites_from_stub(stub);
        }
    }

    pub fn collect_composites_from_library(&mut self, input: &Library) {
        for (loc, c) in library_composites(input) {
            self.collect_composite(loc, c);
        }
        for (_, stub) in &input.stubs {
            self.collect_composites_from_stub(stub);
        }
    }

    pub fn collect_composites_from_aleo_program(&mut self, input: &AleoProgram) {
        let program = input.stub_id.as_symbol();
        for (name, c) in &input.composites {
            self.collect_composite(Location::new(program, vec![*name]), c);
        }
    }

    pub fn collect_composites_from_stub(&mut self, stub: &Stub) {
        match stub {
            Stub::FromLeo { program, .. } => self.collect_composites_from_program(program),
            Stub::FromAleo { program, .. } => self.collect_composites_from_aleo_program(program),
            Stub::FromLibrary { library, .. } => self.collect_composites_from_library(library),
        }
    }

    fn collect_composite(&mut self, loc: Location, c: &Composite) {
        // A composite may be reachable through multiple stub paths (e.g. a library imported
        // by both the main program and a consumed library); skip reconstruction on revisit to
        // avoid redundant cloning and wrapper-insertion work.
        if self.composites.contains_key(&loc) {
            return;
        }
        self.program = loc.program;
        let reconstructed = self.reconstruct_composite(c.clone());
        self.composites.insert(loc, reconstructed);
    }
}

impl UnitReconstructor for OptionLoweringVisitor<'_> {
    fn reconstruct_library(&mut self, input: Library) -> Library {
        self.program = input.name;

        // Reconstruct everything that may produce Optional wrapper structs before pulling
        // the final `structs:` list, so wrappers generated in submodules or function bodies
        // are included.
        let modules = input.modules.into_iter().map(|(id, m)| (id, self.reconstruct_module(m))).collect();
        let consts = input
            .consts
            .into_iter()
            .map(|(i, c)| match self.reconstruct_const(c) {
                (Statement::Const(declaration), _) => (i, declaration),
                _ => panic!("`reconstruct_const` can only return `Statement::Const`"),
            })
            .collect();
        let functions = input.functions.into_iter().map(|(i, f)| (i, self.reconstruct_function(f))).collect();
        let stubs = input.stubs.into_iter().map(|(id, stub)| (id, self.reconstruct_stub(stub))).collect();
        let structs = items_at_path(&self.composites, input.name, &[]).collect();

        Library { name: input.name, modules, consts, structs, functions, interfaces: input.interfaces, stubs }
    }

    fn reconstruct_program(&mut self, input: Program) -> Program {
        Program {
            modules: input.modules.into_iter().map(|(id, module)| (id, self.reconstruct_module(module))).collect(),
            imports: input.imports,
            stubs: input.stubs.into_iter().map(|(id, stub)| (id, self.reconstruct_stub(stub))).collect(),
            program_scopes: input
                .program_scopes
                .into_iter()
                .map(|(id, scope)| (id, self.reconstruct_program_scope(scope)))
                .collect(),
        }
    }

    fn reconstruct_program_scope(&mut self, input: ProgramScope) -> ProgramScope {
        self.program = input.program_id.as_symbol();
        let program_name = self.program;

        // Reconstruct everything that may produce Optional wrapper structs before pulling
        // the final `composites:` list.
        let consts = input
            .consts
            .into_iter()
            .map(|(i, c)| match self.reconstruct_const(c) {
                (Statement::Const(decl), _) => (i, decl),
                _ => panic!("`reconstruct_const` can only return `Statement::Const`"),
            })
            .collect();
        let mappings = input.mappings.into_iter().map(|(id, m)| (id, self.reconstruct_mapping(m))).collect();
        let storage_variables =
            input.storage_variables.into_iter().map(|(id, v)| (id, self.reconstruct_storage_variable(v))).collect();
        let functions = input.functions.into_iter().map(|(i, f)| (i, self.reconstruct_function(f))).collect();
        let interfaces = input.interfaces.into_iter().map(|(i, int)| (i, self.reconstruct_interface(int))).collect();
        let constructor = input.constructor.map(|c| self.reconstruct_constructor(c));
        let composites = items_at_path(&self.composites, program_name, &[]).collect();

        ProgramScope { consts, composites, mappings, storage_variables, functions, interfaces, constructor, ..input }
    }

    fn reconstruct_module(&mut self, input: Module) -> Module {
        self.program = input.unit_name;
        self.in_module_scope(&input.path.clone(), |slf| Module {
            consts: input
                .consts
                .into_iter()
                .map(|(i, c)| match slf.reconstruct_const(c) {
                    (Statement::Const(declaration), _) => (i, declaration),
                    _ => panic!("`reconstruct_const` can only return `Statement::Const`"),
                })
                .collect(),
            composites: items_at_path(&slf.composites, slf.program, &input.path).collect(),
            functions: input.functions.into_iter().map(|(i, f)| (i, slf.reconstruct_function(f))).collect(),
            interfaces: input.interfaces.into_iter().map(|(i, int)| (i, slf.reconstruct_interface(int))).collect(),
            ..input
        })
    }

    fn reconstruct_function(&mut self, input: Function) -> Function {
        self.function = Some(input.identifier.name);
        Function {
            const_parameters: input
                .const_parameters
                .iter()
                .map(|param| ConstParameter {
                    type_: self.reconstruct_type_node(param.type_.clone()).0,
                    ..param.clone()
                })
                .collect(),
            input: input
                .input
                .iter()
                .map(|input| Input { type_: self.reconstruct_type_node(input.type_.clone()).0, ..input.clone() })
                .collect(),
            output: input
                .output
                .iter()
                .map(|output| Output { type_: self.reconstruct_type_node(output.type_.clone()).0, ..output.clone() })
                .collect(),
            output_type: self.reconstruct_type(input.output_type).0,
            block: self.reconstruct_block(input.block).0,
            ..input
        }
    }
}
