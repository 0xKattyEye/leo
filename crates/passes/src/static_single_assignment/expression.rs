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

use leo_ast::{
    ArrayAccess, ArrayExpression, BinaryExpression, CallExpression, CastExpression, Composite, CompositeExpression,
    CompositeFieldInitializer, DynamicOpExpression, DynamicOpKind, Expression, ExpressionConsumer, Identifier,
    IntrinsicExpression, Literal, MemberAccess, Node, Path, RepeatExpression, Statement, TernaryExpression,
    TupleAccess, TupleExpression, Type, UnaryExpression, UnitExpression,
};
use leo_span::{Symbol, sym};

use indexmap::IndexMap;

impl SsaFormingVisitor<'_> {
    /// Consume `input` directly into `out` and assign it to a variable (unless it's already an Identifier).
    #[inline]
    pub(crate) fn consume_expression_and_define_into(
        &mut self,
        input: Expression,
        out: &mut Vec<Statement>,
    ) -> Expression {
        let expr = self.consume_expression_into(input, out);
        if matches!(expr, Expression::Path(..) | Expression::Unit(..) | Expression::Err(..)) {
            expr
        } else {
            let (place, statement) = self.unique_simple_definition(expr);
            out.push(statement);
            Path::from(place).to_local().into()
        }
    }

    /// Consume an expression and append any generated statements directly into `out`.
    pub(crate) fn consume_expression_into(&mut self, input: Expression, out: &mut Vec<Statement>) -> Expression {
        match input {
            Expression::ArrayAccess(e) => {
                let array = self.consume_expression_and_define_into(e.array, out);
                ArrayAccess { array, ..*e }.into()
            }
            Expression::MemberAccess(e) => {
                if let Expression::Path(path) = &e.inner
                    && path.identifier().name == sym::SelfLower
                {
                    return (*e).into();
                }
                let inner = self.consume_expression_and_define_into(e.inner, out);
                MemberAccess { inner, ..*e }.into()
            }
            Expression::TupleAccess(e) => {
                let tuple = self.consume_expression_and_define_into(e.tuple, out);
                TupleAccess { tuple, ..*e }.into()
            }
            Expression::Array(e) => {
                let elements = e
                    .elements
                    .into_iter()
                    .map(|element| self.consume_expression_and_define_into(element, out))
                    .collect();
                ArrayExpression { elements, ..e }.into()
            }
            Expression::Binary(e) => {
                let left = self.consume_expression_and_define_into(e.left, out);
                let right = self.consume_expression_and_define_into(e.right, out);
                BinaryExpression { left, right, ..*e }.into()
            }
            Expression::Call(e) => {
                let arguments = e
                    .arguments
                    .into_iter()
                    .map(|argument| self.consume_expression_and_define_into(argument, out))
                    .collect();
                CallExpression { arguments, ..*e }.into()
            }
            Expression::DynamicOp(e) => {
                let target_program = self.consume_expression_and_define_into(e.target_program, out);
                let network = e.network.map(|n| self.consume_expression_and_define_into(n, out));
                let kind = match e.kind {
                    DynamicOpKind::Call { function, arguments } => {
                        let arguments = arguments
                            .into_iter()
                            .map(|argument| self.consume_expression_and_define_into(argument, out))
                            .collect();
                        DynamicOpKind::Call { function, arguments }
                    }
                    DynamicOpKind::Read { storage } => DynamicOpKind::Read { storage },
                    DynamicOpKind::Op { member, op, arguments } => {
                        let arguments = arguments
                            .into_iter()
                            .map(|argument| self.consume_expression_and_define_into(argument, out))
                            .collect();
                        DynamicOpKind::Op { member, op, arguments }
                    }
                };
                DynamicOpExpression { target_program, network, kind, ..*e }.into()
            }
            Expression::Cast(e) => {
                let expression = self.consume_expression_and_define_into(e.expression, out);
                CastExpression { expression, ..*e }.into()
            }
            Expression::Composite(e) => self.consume_composite_init_into(e, out),
            Expression::Path(path) => self.rename_path(path),
            Expression::Literal(e) => e.into(),
            Expression::Repeat(e) => {
                let expr = self.consume_expression_and_define_into(e.expr, out);
                RepeatExpression { expr, ..*e }.into()
            }
            Expression::Ternary(e) => self.consume_ternary_into(*e, out),
            Expression::Tuple(e) => {
                let elements = e
                    .elements
                    .into_iter()
                    .map(|element| self.consume_expression_and_define_into(element, out))
                    .collect();
                TupleExpression { elements, ..e }.into()
            }
            Expression::Unary(e) => {
                let receiver = self.consume_expression_and_define_into(e.receiver, out);
                UnaryExpression { receiver, ..*e }.into()
            }
            Expression::Unit(e) => e.into(),
            Expression::Intrinsic(e) => {
                let arguments =
                    e.arguments.into_iter().map(|arg| self.consume_expression_and_define_into(arg, out)).collect();
                IntrinsicExpression { arguments, ..*e }.into()
            }
            Expression::Async(e) => e.into(),
            Expression::Err(e) => e.into(),
        }
    }

    #[inline]
    fn rename_path(&self, path: Path) -> Expression {
        if let Some(name) = path.try_local_symbol() {
            let name = self.rename_table.lookup(name).unwrap_or(name);
            path.with_updated_last_symbol(name).into()
        } else {
            path.into()
        }
    }

    pub(crate) fn consume_ternary_into(&mut self, input: TernaryExpression, out: &mut Vec<Statement>) -> Expression {
        let cond_expr = self.consume_expression_and_define_into(input.condition, out);
        let if_true_expr = self.consume_expression_and_define_into(input.if_true, out);
        let if_false_expr = self.consume_expression_and_define_into(input.if_false, out);
        TernaryExpression { condition: cond_expr, if_true: if_true_expr, if_false: if_false_expr, ..input }.into()
    }

    fn consume_composite_init_into(&mut self, input: CompositeExpression, out: &mut Vec<Statement>) -> Expression {
        let composite_location = input.path.expect_global_location();
        let composite_definition: &Composite = self
            .state
            .symbol_table
            .lookup_record(self.program, composite_location)
            .or_else(|| self.state.symbol_table.lookup_struct(self.program, composite_location))
            .expect("Type checking guarantees this definition exists.");
        let is_record = composite_definition.is_record;
        let definition_member_names: Vec<Symbol> =
            composite_definition.members.iter().map(|member| member.identifier.name).collect();
        let definition_member_types: Vec<(Symbol, Type)> = if input.base.is_some() {
            composite_definition.members.iter().map(|member| (member.identifier.name, member.type_.ty())).collect()
        } else {
            Vec::new()
        };

        let mut member_map: IndexMap<Symbol, CompositeFieldInitializer> =
            IndexMap::with_capacity(definition_member_names.len());
        for arg in input.members {
            let expression = if let Some(expr) = arg.expression {
                self.consume_expression_and_define_into(expr, out)
            } else {
                self.rename_path(Path::from(arg.identifier).to_local())
            };
            member_map.insert(arg.identifier.name, CompositeFieldInitializer { expression: Some(expression), ..arg });
        }

        if let Some(base) = input.base {
            let base_expr = self.consume_expression_and_define_into(*base, out);
            let base_span = base_expr.span();
            for (name, member_type) in &definition_member_types {
                if member_map.contains_key(name) {
                    continue;
                }
                let access_id = self.state.node_builder.next_id();
                self.state.type_table.insert(access_id, *member_type);
                let access = MemberAccess {
                    inner: base_expr.clone(),
                    name: Identifier::new(*name, self.state.node_builder.next_id()),
                    span: base_span,
                    id: access_id,
                };
                member_map.insert(
                    *name,
                    CompositeFieldInitializer {
                        identifier: Identifier::new(*name, self.state.node_builder.next_id()),
                        expression: Some(access.into()),
                        span: base_span,
                        id: self.state.node_builder.next_id(),
                    },
                );
            }
        }

        let mut reordered_members = Vec::with_capacity(member_map.len());
        if is_record {
            reordered_members.push(member_map.shift_remove(&sym::owner).unwrap());
        }
        for name in &definition_member_names {
            if !(is_record && matches!(*name, sym::owner)) {
                reordered_members.push(member_map.shift_remove(name).unwrap());
            }
        }

        CompositeExpression { members: reordered_members, base: None, ..input }.into()
    }
}

impl ExpressionConsumer for SsaFormingVisitor<'_> {
    type Output = (Expression, Vec<Statement>);

    fn consume_array_access(&mut self, input: ArrayAccess) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(ArrayAccess { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_member_access(&mut self, input: MemberAccess) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(MemberAccess { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_tuple_access(&mut self, input: TupleAccess) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(TupleAccess { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_array(&mut self, input: ArrayExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(ArrayExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_binary(&mut self, input: BinaryExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(BinaryExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_call(&mut self, input: CallExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(CallExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_dynamic_op(&mut self, input: DynamicOpExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(DynamicOpExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_cast(&mut self, input: CastExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(CastExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_composite_init(&mut self, input: CompositeExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_composite_init_into(input, &mut out);
        (expr, out)
    }

    fn consume_path(&mut self, path: Path) -> Self::Output {
        (self.rename_path(path), Default::default())
    }

    fn consume_literal(&mut self, input: Literal) -> Self::Output {
        (input.into(), Default::default())
    }

    fn consume_repeat(&mut self, input: RepeatExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(RepeatExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_ternary(&mut self, input: TernaryExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_ternary_into(input, &mut out);
        (expr, out)
    }

    fn consume_tuple(&mut self, input: TupleExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(TupleExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_unary(&mut self, input: UnaryExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(UnaryExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_unit(&mut self, input: UnitExpression) -> Self::Output {
        (input.into(), Default::default())
    }

    fn consume_intrinsic(&mut self, input: leo_ast::IntrinsicExpression) -> Self::Output {
        let mut out = Vec::new();
        let expr = self.consume_expression_into(leo_ast::IntrinsicExpression { ..input }.into(), &mut out);
        (expr, out)
    }

    fn consume_async(&mut self, input: leo_ast::AsyncExpression) -> Self::Output {
        (input.into(), Default::default())
    }
}
