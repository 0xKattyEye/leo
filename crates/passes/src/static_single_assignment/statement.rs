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

use super::SsaFormingVisitor;
use crate::ScopeSnapshot;

use leo_ast::{
    AssertStatement, AssertVariant, AssignStatement, Block, ConditionalStatement, ConstDeclaration, DefinitionPlace,
    DefinitionStatement, Expression, ExpressionStatement, Identifier, IterationStatement, Node, Path, ReturnStatement,
    Statement, StatementConsumer, TernaryExpression, TypeKind,
};
use leo_span::Symbol;

impl SsaFormingVisitor<'_> {
    /// Consumes a single statement and appends all lowered statements directly into `out`.
    pub(crate) fn consume_statement_into(&mut self, input: Statement, out: &mut Vec<Statement>) {
        match input {
            Statement::Assert(stmt) => self.consume_assert_into(stmt, out),
            Statement::Assign(stmt) => self.consume_assign_into(*stmt, out),
            Statement::Block(stmt) => self.consume_block_into(stmt, out),
            Statement::Conditional(stmt) => self.consume_conditional_into(stmt, out),
            Statement::Const(_) => {
                // Constants have been propagated everywhere by this point, so we no longer need const declarations.
            }
            Statement::Definition(stmt) => self.consume_definition_into(stmt, out),
            Statement::Expression(stmt) => {
                let expr = self.consume_expression_into(stmt.expression, out);
                out.push(ExpressionStatement { expression: expr, ..stmt }.into());
            }
            Statement::Iteration(_) => {
                panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
            }
            Statement::Return(stmt) => self.consume_return_into(stmt, out),
        }
    }

    fn consume_assert_into(&mut self, input: AssertStatement, out: &mut Vec<Statement>) {
        let variant = match input.variant {
            AssertVariant::Assert(expr) => AssertVariant::Assert(self.consume_expression_and_define_into(expr, out)),
            AssertVariant::AssertEq(left, right) => {
                let left = self.consume_expression_and_define_into(left, out);
                let right = self.consume_expression_and_define_into(right, out);
                AssertVariant::AssertEq(left, right)
            }
            AssertVariant::AssertNeq(left, right) => {
                let left = self.consume_expression_and_define_into(left, out);
                let right = self.consume_expression_and_define_into(right, out);
                AssertVariant::AssertNeq(left, right)
            }
        };
        out.push(AssertStatement { variant, ..input }.into());
    }

    fn consume_assign_into(&mut self, mut assign: AssignStatement, out: &mut Vec<Statement>) {
        let value = self.consume_expression_into(assign.value, out);
        if let Expression::Path(path) = assign.place {
            let new_place = self.rename_identifier(*path.identifier());
            out.push(self.simple_definition(new_place, value));
        } else {
            let mut place = &mut assign.place;
            loop {
                match place {
                    Expression::ArrayAccess(array_access) => place = &mut array_access.array,
                    Expression::MemberAccess(member_access) => place = &mut member_access.inner,
                    Expression::TupleAccess(tuple_access) => place = &mut tuple_access.tuple,
                    expr @ Expression::Path(..) => {
                        *expr = self.consume_expression_into(std::mem::take(expr), out);
                        assign.value = value;
                        out.push(assign.into());
                        return;
                    }
                    _ => panic!("Type checking should have ensured this is not possible."),
                }
            }
        }
    }

    #[inline]
    fn consume_block_into(&mut self, block: Block, out: &mut Vec<Statement>) {
        out.reserve(block.statements.len());
        for statement in block.statements {
            self.consume_statement_into(statement, out);
        }
    }

    fn consume_conditional_into(&mut self, conditional: ConditionalStatement, out: &mut Vec<Statement>) {
        // Simplify the condition and add it into the rename table.
        let condition = self.consume_expression_and_define_into(conditional.condition, out);

        // Enter a scope for the then-block.
        self.push();
        let then = Block {
            span: conditional.then.span,
            id: conditional.then.id,
            statements: self.consume_block(conditional.then),
        };
        let if_table = self.rename_table.pop_snapshot();

        // Enter a scope for the otherwise-block.
        self.push();
        let otherwise = conditional.otherwise.map(|otherwise| {
            Box::new(Statement::Block(match *otherwise {
                Statement::Block(block) => Block {
                    span: block.span,
                    id: block.id,
                    statements: self.consume_block(block),
                },
                Statement::Conditional(conditional) => Block {
                    span: conditional.span,
                    id: conditional.id,
                    statements: self.consume_conditional(conditional),
                },
                _ => panic!(
                    "Type checking guarantees that the otherwise-block of a conditional statement is a block or another conditional statement."
                ),
            }))
        });
        let else_table = self.rename_table.pop_snapshot();

        // Add reconstructed conditional statement to the list of produced statements.
        out.push(ConditionalStatement { condition: condition.clone(), then, otherwise, ..conditional }.into());

        // For each variable written in either branch (preserving `if` then `else` first-write order),
        // instantiate a phi function if the variable existed before the `ConditionalStatement`.
        for &(symbol, _, _) in &if_table.entries {
            self.emit_phi_if_live(symbol, &condition, &if_table, &else_table, out);
        }
        for &(symbol, _, _) in &else_table.entries {
            if if_table.get(symbol).is_none() {
                self.emit_phi_if_live(symbol, &condition, &if_table, &else_table, out);
            }
        }
    }

    fn emit_phi_if_live(
        &mut self,
        symbol: Symbol,
        condition: &Expression,
        if_table: &ScopeSnapshot,
        else_table: &ScopeSnapshot,
        out: &mut Vec<Statement>,
    ) {
        if self.rename_table.lookup(symbol).is_none() {
            return;
        }
        let create_phi_argument = |slf: &Self, table: &ScopeSnapshot, symbol: Symbol| -> Expression {
            let (name, id) = table
                .get(symbol)
                .or_else(|| slf.rename_table.lookup_entry(symbol))
                .unwrap_or_else(|| panic!("Symbol {symbol} should exist in the program."));
            Path::from(Identifier { name, span: Default::default(), id }).to_local().into()
        };

        let new_name = self.state.assigner.unique_symbol(symbol, "$");
        let if_true = create_phi_argument(self, if_table, symbol);
        let if_false = create_phi_argument(self, else_table, symbol);

        let id = self.state.node_builder.next_id();
        let Some(type_) = self.state.type_table.get(&if_true.id()) else {
            panic!("Type checking guarantees that all expressions have a type.");
        };
        self.state.type_table.insert(id, type_);

        let value = self.consume_ternary_into(
            TernaryExpression { condition: condition.clone(), if_true, if_false, span: Default::default(), id },
            out,
        );

        let id = self
            .rename_table
            .lookup_id(symbol)
            .unwrap_or_else(|| panic!("The ID for the symbol `{symbol}` should already exist in the rename table."));

        self.rename_table.update(symbol, new_name, id);
        let identifier = Identifier { name: new_name, span: Default::default(), id };
        out.push(self.simple_definition(identifier, value));
    }

    fn consume_definition_into(&mut self, definition: DefinitionStatement, out: &mut Vec<Statement>) {
        match definition.place {
            DefinitionPlace::Single(identifier) => {
                let value = self.consume_expression_into(definition.value, out);
                let new_identifier = if self.rename_defs { self.rename_identifier(identifier) } else { identifier };
                out.push(self.simple_definition(new_identifier, value));
            }
            DefinitionPlace::Multiple(identifiers) => {
                let new_identifiers = if self.rename_defs {
                    identifiers.into_iter().map(|id| self.rename_identifier(id)).collect()
                } else {
                    identifiers
                };

                let value = self.consume_expression_into(definition.value, out);

                if let Some(type_) = self.state.type_table.get(&value.id())
                    && let TypeKind::Tuple(tuple_type) = self.state.types.resolve(type_)
                {
                    for (identifier, element_type) in new_identifiers.iter().zip(tuple_type.elements()) {
                        self.state.type_table.insert(identifier.id(), self.state.types.intern(element_type));
                    }
                }

                let place = DefinitionPlace::Multiple(new_identifiers);
                out.push(DefinitionStatement { place, type_: None, value, ..definition }.into());
            }
        }
    }

    fn consume_return_into(&mut self, mut input: ReturnStatement, out: &mut Vec<Statement>) {
        if let Expression::Tuple(tuple_expr) = &mut input.expression {
            for element in tuple_expr.elements.iter_mut() {
                *element = self.consume_expression_and_define_into(std::mem::take(element), out);
            }
            out.push(input.into());
        } else {
            input.expression = self.consume_expression_and_define_into(input.expression, out);
            out.push(input.into());
        }
    }
}

impl StatementConsumer for SsaFormingVisitor<'_> {
    type Output = Vec<Statement>;

    fn consume_assert(&mut self, input: AssertStatement) -> Self::Output {
        let mut out = Vec::new();
        self.consume_assert_into(input, &mut out);
        out
    }

    fn consume_assign(&mut self, assign: AssignStatement) -> Self::Output {
        let mut out = Vec::new();
        self.consume_assign_into(assign, &mut out);
        out
    }

    fn consume_block(&mut self, block: Block) -> Self::Output {
        let mut out = Vec::with_capacity(block.statements.len());
        self.consume_block_into(block, &mut out);
        out
    }

    fn consume_conditional(&mut self, conditional: ConditionalStatement) -> Self::Output {
        let mut out = Vec::new();
        self.consume_conditional_into(conditional, &mut out);
        out
    }

    fn consume_const(&mut self, _: ConstDeclaration) -> Self::Output {
        Vec::new()
    }

    fn consume_definition(&mut self, definition: DefinitionStatement) -> Self::Output {
        let mut out = Vec::new();
        self.consume_definition_into(definition, &mut out);
        out
    }

    fn consume_expression_statement(&mut self, input: ExpressionStatement) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(input.expression, &mut out);
        out.push(ExpressionStatement { expression: expr, ..input }.into());
        out
    }

    fn consume_iteration(&mut self, _input: IterationStatement) -> Self::Output {
        panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
    }

    fn consume_return(&mut self, input: ReturnStatement) -> Self::Output {
        let mut out = Vec::new();
        self.consume_return_into(input, &mut out);
        out
    }
}
