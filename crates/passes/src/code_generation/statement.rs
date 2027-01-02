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

use super::*;

use leo_ast::{
    AssertStatement, AssertVariant, AssignStatement, Block, ConditionalStatement, DefinitionPlace, DefinitionStatement,
    Expression, ExpressionStatement, IterationStatement, Mode, Output, ReturnStatement, Statement, TypeKind, Variant,
};

use indexmap::IndexMap;

impl CodeGeneratingVisitor<'_> {
    fn visit_statement_into(&mut self, input: &Statement, out: &mut Vec<AleoStmt>) {
        match input {
            Statement::Assert(stmt) => self.visit_assert_into(stmt, out),
            Statement::Assign(stmt) => out.push(self.visit_assign(stmt)),
            Statement::Block(stmt) => self.visit_block_into(stmt, out),
            Statement::Conditional(stmt) => self.visit_conditional_into(stmt, out),
            Statement::Const(_) => {
                panic!("`ConstStatement`s should not be in the AST at this phase of compilation.")
            }
            Statement::Definition(stmt) => self.visit_definition_into(stmt, out),
            Statement::Expression(stmt) => self.visit_expression_statement_into(stmt, out),
            Statement::Iteration(stmt) => out.push(self.visit_iteration(stmt)),
            Statement::Return(stmt) => self.visit_return_into(stmt, out),
        }
    }

    fn visit_assert_into(&mut self, input: &AssertStatement, out: &mut Vec<AleoStmt>) {
        match &input.variant {
            AssertVariant::Assert(expr) => {
                let operand = self.visit_expression_into(expr, out);
                let operand = operand.expect("Trying to assert an empty expression.");
                out.push(AleoStmt::AssertEq(operand, AleoExpr::Bool(true)));
            }
            AssertVariant::AssertEq(left, right) => {
                let left = self.visit_expression_into(left, out);
                let right = self.visit_expression_into(right, out);
                match (left, right) {
                    (Some(left), Some(right)) => out.push(AleoStmt::AssertEq(left, right)),
                    // Unit == Unit is trivially true; no instruction is needed.
                    (None, None) => {}
                    _ => panic!("Both operands of assert_eq must have the same type."),
                }
            }
            AssertVariant::AssertNeq(left, right) => {
                let left = self.visit_expression_into(left, out);
                let right = self.visit_expression_into(right, out);
                match (left, right) {
                    (Some(left), Some(right)) => out.push(AleoStmt::AssertNeq(left, right)),
                    // Unit != Unit is trivially false; emit an instruction that always fails.
                    (None, None) => out.push(AleoStmt::AssertEq(AleoExpr::Bool(false), AleoExpr::Bool(true))),
                    _ => panic!("Both operands of assert_neq must have the same type."),
                }
            }
        }
    }

    fn visit_return_into(&mut self, input: &ReturnStatement, out: &mut Vec<AleoStmt>) {
        let Some(function) = self.current_function else {
            // Constructors can only return the unit literal.
            out.push(AleoStmt::BranchEq(AleoExpr::Bool(true), AleoExpr::Bool(true), CONSTRUCTOR_END_LABEL.to_owned()));
            return;
        };

        let mut operands: IndexMap<AleoExpr, &Output> = IndexMap::with_capacity(function.output.len());

        if let Expression::Tuple(tuple) = &input.expression {
            // Now tuples only appear in return position, so let's handle this
            // ourselves.
            let outputs = &function.output;
            assert_eq!(tuple.elements.len(), outputs.len());

            for (expr, output) in tuple.elements.iter().zip_eq(outputs) {
                if let Some(operand) = self.visit_expression_into(expr, out) {
                    if self.internal_record_inputs.contains(&operand) || operands.contains_key(&operand) {
                        // We can't output an internal record we received as input.
                        // We also can't output the same value twice.
                        // Either way, clone it.
                        let new_operand = self.clone_register_into(&operand, output.type_.kind(), out);
                        operands.insert(new_operand, output);
                    } else {
                        operands.insert(operand, output);
                    }
                }
            }
        } else {
            // Not a tuple - only one output.
            if let Some(operand) = self.visit_expression_into(&input.expression, out) {
                let output = &function.output[0];

                if self.internal_record_inputs.contains(&operand) {
                    // We can't output an internal record we received as input.
                    let new_operand = self.clone_register_into(&operand, &function.output_type, out);
                    operands.insert(new_operand, output);
                } else {
                    operands.insert(operand, output);
                }
            }
        }

        out.reserve(operands.len());
        for (operand, output) in operands {
            let visibility = match (self.variant.unwrap(), output.mode) {
                (Variant::EntryPoint, Mode::None) => Some(AleoVisibility::Private),
                (Variant::View, Mode::None) => Some(AleoVisibility::Public),
                (_, mode) => AleoVisibility::maybe_from(mode),
            };
            if let TypeKind::Future(_) = output.type_.kind() {
                out.push(AleoStmt::Output(
                    operand,
                    AleoType::Future {
                        name: function.identifier.to_string(),
                        program: self.program_id.unwrap().as_symbol().to_string(),
                    },
                    None,
                ));
            } else if matches!(output.type_.kind(), TypeKind::DynRecord) {
                out.push(AleoStmt::Output(operand, AleoType::DynamicRecord, None));
            } else if output.type_.kind().is_empty() {
                // do nothing
            } else {
                let (output_type, output_viz) = self.visit_type_with_visibility(output.type_.kind(), visibility);
                out.push(AleoStmt::Output(operand, output_type, output_viz));
            }
        }
    }

    fn visit_definition_into(&mut self, input: &DefinitionStatement, out: &mut Vec<AleoStmt>) {
        match (&input.place, &input.value) {
            (DefinitionPlace::Single(identifier), _) => {
                if let Some(operand) = self.visit_expression_into(&input.value, out) {
                    self.variable_mapping.insert(identifier.name, operand);
                }
            }
            (
                DefinitionPlace::Multiple(identifiers),
                Expression::Call(_) | Expression::DynamicOp(_) | Expression::Intrinsic(_),
            ) => {
                let operand = self.visit_expression_into(&input.value, out);
                let Some(AleoExpr::Tuple(elems)) = operand else {
                    panic!("Definition with multiple identifiers should yield a tuple")
                };
                // Add the destinations to the variable mapping.
                for (identifier, operand) in identifiers.iter().zip_eq(elems.iter()) {
                    self.variable_mapping.insert(identifier.name, operand.clone());
                }
            }
            _ => panic!("Previous passes should have ensured that a definition with multiple identifiers is a `Call`."),
        }
    }

    fn visit_expression_statement_into(&mut self, input: &ExpressionStatement, out: &mut Vec<AleoStmt>) {
        let _ = self.visit_expression_into(&input.expression, out);
    }

    fn visit_assign(&mut self, _input: &AssignStatement) -> AleoStmt {
        panic!("AssignStatement's should not exist in SSA form.")
    }

    fn visit_conditional_into(&mut self, _input: &ConditionalStatement, out: &mut Vec<AleoStmt>) {
        // Note that this unwrap is safe because we set the variant before traversing the function.
        if !self.variant.unwrap().is_finalize() {
            panic!("`ConditionalStatement`s should not be in the AST at this phase of compilation.")
        } else {
            // Construct a label for the end of the `then` block.
            let end_then_label = format!("end_then_{}_{}", self.conditional_depth, self.next_label);
            self.next_label += 1;
            // Construct a label for the end of the `otherwise` block if it exists.
            let (has_otherwise, end_otherwise_label) = {
                match _input.otherwise.is_some() {
                    true => {
                        // Construct a label for the end of the `otherwise` block.
                        let end_otherwise_label =
                            { format!("end_otherwise_{}_{}", self.conditional_depth, self.next_label) };
                        self.next_label += 1;
                        (true, end_otherwise_label)
                    }
                    false => (false, String::new()),
                }
            };

            // Increment the conditional depth.
            self.conditional_depth += 1;

            // Create a `branch` instruction.
            let condition = self.visit_expression_into(&_input.condition, out);
            let condition = condition.expect("Trying to branch on an empty expression");
            out.push(AleoStmt::BranchEq(condition, AleoExpr::Bool(false), end_then_label.clone()));

            // Visit the `then` block.
            self.visit_block_into(&_input.then, out);
            // If the `otherwise` block is present, add a branch instruction to jump to the end of the `otherwise` block.
            if has_otherwise {
                out.push(AleoStmt::BranchEq(AleoExpr::Bool(true), AleoExpr::Bool(true), end_otherwise_label.clone()));
            }

            // Add a label for the end of the `then` block.
            out.push(AleoStmt::Position(end_then_label));

            // Visit the `otherwise` block.
            if let Some(else_block) = &_input.otherwise {
                // Visit the `otherwise` block.
                self.visit_statement_into(else_block, out);
                // Add a label for the end of the `otherwise` block.
                out.push(AleoStmt::Position(end_otherwise_label));
            }

            // Decrement the conditional depth.
            self.conditional_depth -= 1;
        }
    }

    fn visit_iteration(&mut self, _input: &IterationStatement) -> AleoStmt {
        panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
    }

    pub(crate) fn visit_block(&mut self, input: &Block) -> Vec<AleoStmt> {
        let mut statements = Vec::with_capacity(input.statements.len().saturating_mul(4));
        self.visit_block_into(input, &mut statements);
        statements
    }

    fn visit_block_into(&mut self, input: &Block, out: &mut Vec<AleoStmt>) {
        out.reserve(input.statements.len().saturating_mul(2));
        for stmt in &input.statements {
            self.visit_statement_into(stmt, out);
        }
    }
}
