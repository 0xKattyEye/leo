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

use super::DeadCodeEliminatingVisitor;

use leo_ast::*;

impl DeadCodeEliminatingVisitor<'_> {
    /// Walks `ty` in place without cloning to mark any variables referenced in type arguments.
    fn mark_used_in_type(&mut self, ty: &mut TypeKind) {
        match ty {
            TypeKind::Array(arr) => {
                self.mark_used_in_type(&mut arr.element_type);
                self.mark_used_in_expr(&mut arr.length);
            }
            TypeKind::Composite(comp) => {
                for arg in &mut comp.const_arguments {
                    self.mark_used_in_expr(arg);
                }
            }
            TypeKind::Optional(opt) => self.mark_used_in_type(&mut opt.inner),
            TypeKind::Vector(vec_ty) => self.mark_used_in_type(&mut vec_ty.element_type),
            TypeKind::Address
            | TypeKind::Boolean
            | TypeKind::DynRecord
            | TypeKind::Err
            | TypeKind::Field
            | TypeKind::Future(_)
            | TypeKind::Group
            | TypeKind::Ident(_)
            | TypeKind::Identifier
            | TypeKind::Integer(_)
            | TypeKind::Mapping(_)
            | TypeKind::Numeric
            | TypeKind::Scalar
            | TypeKind::Signature
            | TypeKind::String
            | TypeKind::Tuple(_)
            | TypeKind::Unit => {}
        }
    }

    /// Walks `expr` in place without cloning/rebuilding nodes to mark all referenced paths live.
    fn mark_used_in_expr(&mut self, expr: &mut Expression) {
        match expr {
            Expression::Path(path) => self.mark_used(path.identifier().name),
            Expression::ArrayAccess(access) => {
                self.mark_used_in_expr(&mut access.array);
                self.mark_used_in_expr(&mut access.index);
            }
            Expression::MemberAccess(access) => self.mark_used_in_expr(&mut access.inner),
            Expression::TupleAccess(access) => self.mark_used_in_expr(&mut access.tuple),
            Expression::Array(array) => {
                for element in &mut array.elements {
                    self.mark_used_in_expr(element);
                }
            }
            Expression::Binary(binary) => {
                self.mark_used_in_expr(&mut binary.left);
                self.mark_used_in_expr(&mut binary.right);
            }
            Expression::Call(call) => {
                for arg in &mut call.const_arguments {
                    self.mark_used_in_expr(arg);
                }
                for arg in &mut call.arguments {
                    self.mark_used_in_expr(arg);
                }
            }
            Expression::Cast(cast) => self.mark_used_in_expr(&mut cast.expression),
            Expression::Composite(composite) => {
                for arg in &mut composite.const_arguments {
                    self.mark_used_in_expr(arg);
                }
                for member in &mut composite.members {
                    if let Some(expr) = &mut member.expression {
                        self.mark_used_in_expr(expr);
                    } else {
                        self.mark_used(member.identifier.name);
                    }
                }
                if let Some(base) = &mut composite.base {
                    self.mark_used_in_expr(base);
                }
            }
            Expression::Repeat(repeat) => {
                self.mark_used_in_expr(&mut repeat.expr);
                self.mark_used_in_expr(&mut repeat.count);
            }
            Expression::Ternary(ternary) => {
                self.mark_used_in_expr(&mut ternary.condition);
                self.mark_used_in_expr(&mut ternary.if_true);
                self.mark_used_in_expr(&mut ternary.if_false);
            }
            Expression::Tuple(tuple) => {
                for element in &mut tuple.elements {
                    self.mark_used_in_expr(element);
                }
            }
            Expression::Unary(unary) => self.mark_used_in_expr(&mut unary.receiver),
            Expression::Intrinsic(intr) => {
                for (ty, _) in &mut intr.type_parameters {
                    self.mark_used_in_type(ty);
                }
                for (_, ty, _) in &mut intr.input_types {
                    self.mark_used_in_type(ty);
                }
                for (_, ty, _) in &mut intr.return_types {
                    self.mark_used_in_type(ty);
                }
                for arg in &mut intr.arguments {
                    self.mark_used_in_expr(arg);
                }
            }
            Expression::DynamicOp(op) => {
                self.mark_used_in_type(&mut op.interface);
                self.mark_used_in_expr(&mut op.target_program);
                if let Some(network) = &mut op.network {
                    self.mark_used_in_expr(network);
                }
                match &mut op.kind {
                    DynamicOpKind::Call { arguments, .. } | DynamicOpKind::Op { arguments, .. } => {
                        for arg in arguments {
                            self.mark_used_in_expr(arg);
                        }
                    }
                    DynamicOpKind::Read { .. } => {}
                }
            }
            Expression::Async(async_) => {
                async_.block = self.reconstruct_block(std::mem::take(&mut async_.block)).0;
            }
            Expression::Literal(_) | Expression::Unit(_) | Expression::Err(_) => {}
        }
    }

    /// Reconstructs a single statement in reverse order, appending only live statements to `out`.
    fn reconstruct_statement_into(&mut self, input: Statement, out: &mut Vec<Statement>) {
        match input {
            Statement::Assert(mut input) => {
                match &mut input.variant {
                    AssertVariant::Assert(expr) => self.mark_used_in_expr(expr),
                    AssertVariant::AssertEq(left, right) | AssertVariant::AssertNeq(left, right) => {
                        self.mark_used_in_expr(left);
                        self.mark_used_in_expr(right);
                    }
                }
                out.push(input.into());
            }
            Statement::Assign(_) => {
                panic!("`AssignStatement`s should not exist in the AST at this phase of compilation.");
            }
            Statement::Block(block) => out.push(self.reconstruct_block(block).0.into()),
            Statement::Conditional(mut input) => {
                self.mark_used_in_expr(&mut input.condition);
                input.then = self.reconstruct_block(input.then).0;
                input.otherwise = input.otherwise.map(|n| Box::new(self.reconstruct_statement(*n).0));
                out.push(input.into());
            }
            Statement::Const(mut input) => {
                self.mark_used_in_expr(&mut input.value);
                out.push(input.into());
            }
            Statement::Definition(mut input) => {
                // Check the lhs of the definition to see if any defined variables are used.
                let lhs_is_used = match &input.place {
                    DefinitionPlace::Single(identifier) => self.is_used(identifier.name),
                    DefinitionPlace::Multiple(identifiers) => {
                        identifiers.iter().any(|identifier| self.is_used(identifier.name))
                    }
                };

                if !lhs_is_used && self.can_discard(&input.value) {
                    // Eliminate dead definition without allocating a dummy statement.
                    return;
                }

                self.mark_used_in_expr(&mut input.value);
                out.push(input.into());
            }
            Statement::Expression(mut input) => {
                if self.can_discard(&input.expression) {
                    return;
                }
                self.mark_used_in_expr(&mut input.expression);
                out.push(input.into());
            }
            Statement::Iteration(_) => {
                panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
            }
            Statement::Return(mut input) => {
                self.mark_used_in_expr(&mut input.expression);
                out.push(input.into());
            }
        }
    }
}

impl AstReconstructor for DeadCodeEliminatingVisitor<'_> {
    type AdditionalInput = ();
    type AdditionalOutput = ();

    fn interner(&self) -> &TypeInterner {
        &self.state.types
    }

    /* Expressions */
    fn reconstruct_path(&mut self, input: Path, _additional: &()) -> (Expression, Self::AdditionalOutput) {
        // At this stage, all `Path`s should refer to local variables or mappings, so it's safe to
        // refer to them using the last symbol in the path.
        self.mark_used(input.identifier().name);
        (input.into(), Default::default())
    }

    /* Statements */
    /// Reconstruct an assignment statement by eliminating any dead code.
    fn reconstruct_assign(&mut self, _input: AssignStatement) -> (Statement, Self::AdditionalOutput) {
        panic!("`AssignStatement`s should not exist in the AST at this phase of compilation.")
    }

    /// Reconstructs the statements inside a basic block, eliminating any dead code.
    fn reconstruct_block(&mut self, block: Block) -> (Block, Self::AdditionalOutput) {
        // Reconstruct each statement in reverse, filtering dead statements before collecting.
        let mut statements = Vec::with_capacity(block.statements.len());
        for statement in block.statements.into_iter().rev() {
            self.reconstruct_statement_into(statement, &mut statements);
        }

        // Reverse the direction of `statements`.
        statements.reverse();

        (Block { statements, span: block.span, id: block.id }, Default::default())
    }

    /// Static single assignment replaces definition statements with assignment statements.
    fn reconstruct_definition(&mut self, mut input: DefinitionStatement) -> (Statement, Self::AdditionalOutput) {
        // Check the lhs of the definition to see if any defined variables are used.
        let lhs_is_used = match &input.place {
            DefinitionPlace::Single(identifier) => self.is_used(identifier.name),
            DefinitionPlace::Multiple(identifiers) => {
                identifiers.iter().any(|identifier| self.is_used(identifier.name))
            }
        };

        if !lhs_is_used && self.can_discard(&input.value) {
            // We can eliminate this statement.
            (Statement::dummy(), Default::default())
        } else {
            // We still need it.
            self.mark_used_in_expr(&mut input.value);
            (input.into(), Default::default())
        }
    }

    /// Loop unrolling unrolls and removes iteration statements from the program.
    fn reconstruct_iteration(&mut self, _: IterationStatement) -> (Statement, Self::AdditionalOutput) {
        panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
    }

    fn reconstruct_expression_statement(
        &mut self,
        mut input: ExpressionStatement,
    ) -> (Statement, Self::AdditionalOutput) {
        if self.can_discard(&input.expression) {
            (Statement::dummy(), Default::default())
        } else {
            self.mark_used_in_expr(&mut input.expression);
            (input.into(), Default::default())
        }
    }
}
