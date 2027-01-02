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

use crate::CompilerState;

use leo_ast::{
    BinaryExpression, BinaryOperation, DefinitionPlace, DefinitionStatement, Expression, Identifier, Node as _,
    Statement, TypeKind, TypeNode,
};
use leo_span::Symbol;

use fxhash::FxHashMap;

pub struct DestructuringVisitor<'a> {
    pub state: &'a mut CompilerState,
    /// A mapping between variables and tuple elements.
    pub tuples: FxHashMap<Symbol, Vec<Identifier>>,
}

impl DestructuringVisitor<'_> {
    /// Folds an iterator of expressions into a left-associated chain using `op`.
    ///
    /// Given expressions `[e1, e2, e3]`, this produces `((e1 op e2) op e3)`.
    /// Each intermediate node is assigned a fresh ID and recorded as `Boolean`
    /// in the type table.
    ///
    /// Panics if the iterator is empty.
    pub fn fold_with_op<I>(&mut self, op: BinaryOperation, pieces: I) -> Expression
    where
        I: Iterator<Item = Expression>,
    {
        pieces
            .reduce(|left, right| {
                let expr: Expression = BinaryExpression {
                    op,
                    left,
                    right,
                    span: Default::default(),
                    id: self.state.node_builder.next_id(),
                }
                .into();

                self.state.type_table.insert(expr.id(), leo_ast::Type::BOOLEAN);
                expr
            })
            .expect("fold_with_op called with empty iterator")
    }

    // Given the `expression` of tuple type, make a definition assigning variable to its members.
    //
    // That is, `let (mem1, mem2, mem3...) = expression;`
    pub fn assign_tuple(&mut self, expression: Expression, name: Symbol) -> Statement {
        let TypeKind::Tuple(tuple_type) = self
            .state
            .types
            .resolve(self.state.type_table.get(&expression.id()).expect("Expressions should have types."))
        else {
            panic!("assign_tuple should only be called for tuple types.");
        };

        let new_identifiers: Vec<Identifier> = (0..tuple_type.length())
            .map(|i| {
                let new_symbol = self.state.assigner.unique_symbol(name, format_args!("#{i}#"));
                Identifier::new(new_symbol, self.state.node_builder.next_id())
            })
            .collect();

        Statement::Definition(DefinitionStatement {
            place: DefinitionPlace::Multiple(new_identifiers),
            type_: Some(TypeNode::new(&self.state.types, TypeKind::Tuple(tuple_type.clone()), Default::default())),
            value: expression,
            span: Default::default(),
            id: self.state.node_builder.next_id(),
        })
    }
}
