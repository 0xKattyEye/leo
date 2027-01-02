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

use super::DestructuringVisitor;
use leo_ast::*;
use leo_span::Symbol;

use itertools::{Itertools, izip};

impl DestructuringVisitor<'_> {
    /// Builds an equality or inequality comparison between already-reconstructed tuples.
    /// Tuple equality is conjunctive, while tuple inequality is disjunctive.
    fn reconstruct_tuple_comparison(
        &mut self,
        operation: BinaryOperation,
        left: &[Expression],
        right: &[Expression],
    ) -> Expression {
        use BinaryOperation::*;

        let fold_operation = match operation {
            Eq => And,
            Neq => Or,
            _ => unreachable!("tuple comparisons only support equality and inequality"),
        };

        assert_eq!(left.len(), right.len());

        let comparisons: Vec<Expression> = left
            .iter()
            .zip(right.iter())
            .map(|(left, right)| {
                let comparison: Expression = BinaryExpression {
                    op: operation,
                    left: left.clone(),
                    right: right.clone(),
                    span: Default::default(),
                    id: self.state.node_builder.next_id(),
                }
                .into();

                self.state.type_table.insert(comparison.id(), Type::BOOLEAN);
                comparison
            })
            .collect();

        self.fold_with_op(fold_operation, comparisons.into_iter())
    }

    /// Reconstructs a block into a fresh statement vector, avoiding intermediate per-statement `Vec`s.
    fn reconstruct_block_direct(&mut self, block: Block) -> Block {
        let mut statements = Vec::with_capacity(block.statements.len());
        for statement in block.statements {
            self.reconstruct_stmt_into(statement, &mut statements);
        }
        Block { statements, ..block }
    }

    /// Reconstructs `expression` and, if it has tuple type, materializes it as a `TupleExpression`,
    /// appending any hoisted statements directly into `out`.
    fn reconstruct_expr_tuple_into(&mut self, expression: Expression, out: &mut Vec<Statement>) -> Expression {
        let TypeKind::Tuple(tuple_type) = self
            .state
            .types
            .resolve(self.state.type_table.get(&expression.id()).expect("Expressions should have types."))
        else {
            return self.reconstruct_expr_into(expression, out);
        };

        let new_expression = self.reconstruct_expr_into(expression, out);

        match new_expression {
            Expression::Path(path) => {
                let identifiers = self.tuples.get(&path.identifier().name).expect("Tuples should have been found");
                let elements: Vec<Expression> =
                    identifiers.iter().map(|identifier| Path::from(*identifier).to_local().into()).collect();

                let tuple: Expression =
                    TupleExpression { elements, span: Default::default(), id: self.state.node_builder.next_id() }
                        .into();

                let ty = self.state.types.intern(&TypeKind::Tuple(tuple_type.clone()));
                self.state.type_table.insert(tuple.id(), ty);

                tuple
            }

            tuple @ Expression::Tuple(..) => tuple,

            expr @ (Expression::Call(..) | Expression::DynamicOp(..) | Expression::Intrinsic(..)) => {
                let definition_stmt = self.assign_tuple(expr, Symbol::intern("destructure"));
                let Statement::Definition(DefinitionStatement {
                    place: DefinitionPlace::Multiple(identifiers), ..
                }) = &definition_stmt
                else {
                    panic!("`assign_tuple` always creates a definition with `Multiple`");
                };

                let elements = identifiers.iter().map(|identifier| Path::from(*identifier).to_local().into()).collect();

                let expr = Expression::Tuple(TupleExpression {
                    elements,
                    span: Default::default(),
                    id: self.state.node_builder.next_id(),
                });

                let ty = self.state.types.intern(&TypeKind::Tuple(tuple_type.clone()));
                self.state.type_table.insert(expr.id(), ty);

                out.push(definition_stmt);

                expr
            }

            _ => panic!("Tuples may only be identifiers, tuple literals, or calls."),
        }
    }

    /// Reconstructs a single expression, appending any hoisted statements directly into `out`.
    fn reconstruct_expr_into(&mut self, input: Expression, out: &mut Vec<Statement>) -> Expression {
        match input {
            Expression::Array(mut array) => {
                for element in &mut array.elements {
                    let expr = std::mem::take(element);
                    *element = self.reconstruct_expr_into(expr, out);
                }
                array.into()
            }
            Expression::ArrayAccess(mut access) => {
                access.array = self.reconstruct_expr_into(access.array, out);
                access.index = self.reconstruct_expr_into(access.index, out);
                Expression::ArrayAccess(access)
            }
            Expression::Async(mut async_) => {
                async_.block = self.reconstruct_block_direct(async_.block);
                async_.into()
            }
            Expression::Binary(mut binary) => {
                binary.left = self.reconstruct_expr_tuple_into(binary.left, out);
                binary.right = self.reconstruct_expr_tuple_into(binary.right, out);

                // Tuple equality / inequality expansion
                if matches!(binary.op, BinaryOperation::Eq | BinaryOperation::Neq)
                    && matches!((&binary.left, &binary.right), (Expression::Tuple(_), Expression::Tuple(_)))
                {
                    let (Expression::Tuple(tuple_left), Expression::Tuple(tuple_right)) = (binary.left, binary.right)
                    else {
                        unreachable!();
                    };
                    return self.reconstruct_tuple_comparison(binary.op, &tuple_left.elements, &tuple_right.elements);
                }

                Expression::Binary(binary)
            }
            Expression::Call(mut call) => {
                for arg in &mut call.const_arguments {
                    let expr = std::mem::take(arg);
                    *arg = self.reconstruct_expr_into(expr, out);
                }
                for arg in &mut call.arguments {
                    let expr = std::mem::take(arg);
                    *arg = self.reconstruct_expr_into(expr, out);
                }
                Expression::Call(call)
            }
            Expression::Cast(mut cast) => {
                cast.expression = self.reconstruct_expr_into(cast.expression, out);
                Expression::Cast(cast)
            }
            Expression::Composite(mut composite) => {
                for arg in &mut composite.const_arguments {
                    let expr = std::mem::take(arg);
                    *arg = self.reconstruct_expr_into(expr, out);
                }
                for member in &mut composite.members {
                    if let Some(expr) = member.expression.take() {
                        member.expression = Some(self.reconstruct_expr_into(expr, out));
                    }
                }
                if let Some(base) = &mut composite.base {
                    let expr = std::mem::take(&mut **base);
                    **base = self.reconstruct_expr_into(expr, out);
                }
                composite.into()
            }
            Expression::DynamicOp(mut op) => {
                self.reconstruct_type_in_place(&mut op.interface, out);
                op.target_program = self.reconstruct_expr_into(op.target_program, out);
                if let Some(network) = op.network.take() {
                    op.network = Some(self.reconstruct_expr_into(network, out));
                }
                match &mut op.kind {
                    DynamicOpKind::Call { arguments, .. } | DynamicOpKind::Op { arguments, .. } => {
                        for arg in arguments {
                            let expr = std::mem::take(arg);
                            *arg = self.reconstruct_expr_into(expr, out);
                        }
                    }
                    DynamicOpKind::Read { .. } => {}
                }
                Expression::DynamicOp(op)
            }
            Expression::Intrinsic(mut intr) => {
                for (ty, _) in &mut intr.type_parameters {
                    self.reconstruct_type_in_place(ty, out);
                }
                for (_, ty, _) in &mut intr.input_types {
                    self.reconstruct_type_in_place(ty, out);
                }
                for (_, ty, _) in &mut intr.return_types {
                    self.reconstruct_type_in_place(ty, out);
                }
                for arg in &mut intr.arguments {
                    let expr = std::mem::take(arg);
                    *arg = self.reconstruct_expr_into(expr, out);
                }
                Expression::Intrinsic(intr)
            }
            Expression::MemberAccess(mut access) => {
                access.inner = self.reconstruct_expr_into(access.inner, out);
                Expression::MemberAccess(access)
            }
            Expression::Repeat(mut repeat) => {
                repeat.expr = self.reconstruct_expr_into(repeat.expr, out);
                repeat.count = self.reconstruct_expr_into(repeat.count, out);
                Expression::Repeat(repeat)
            }
            Expression::Ternary(mut ternary) => {
                ternary.condition = self.reconstruct_expr_into(ternary.condition, out);
                ternary.if_true = self.reconstruct_expr_tuple_into(ternary.if_true, out);
                ternary.if_false = self.reconstruct_expr_tuple_into(ternary.if_false, out);

                match (ternary.if_true, ternary.if_false) {
                    (Expression::Tuple(tuple_true), Expression::Tuple(tuple_false)) => {
                        // Aleo's `ternary` opcode doesn't know about tuples, so we have to handle this.
                        let Some(TypeKind::Tuple(tuple_type)) =
                            self.state.type_table.get(&tuple_true.id()).map(|t| self.state.types.resolve(t))
                        else {
                            panic!("Should have tuple type");
                        };

                        // We'll be reusing `condition`, so assign it to a variable.
                        let cond = if let Expression::Path(..) = ternary.condition {
                            ternary.condition
                        } else {
                            let place = Identifier::new(
                                self.state.assigner.unique_symbol("cond", "$$"),
                                self.state.node_builder.next_id(),
                            );

                            let definition = self.state.assigner.simple_definition(
                                place,
                                ternary.condition,
                                self.state.node_builder.next_id(),
                            );

                            out.push(definition);
                            self.state.type_table.insert(place.id(), Type::BOOLEAN);

                            Expression::Path(Path::from(place).to_local())
                        };

                        let mut elements = Vec::with_capacity(tuple_true.elements.len());

                        for (i, (lhs, rhs, ty)) in
                            izip!(tuple_true.elements, tuple_false.elements, tuple_type.elements()).enumerate()
                        {
                            let identifier = Identifier::new(
                                self.state.assigner.unique_symbol(format_args!("ternary_{i}"), "$$"),
                                self.state.node_builder.next_id(),
                            );

                            let expression: Expression = TernaryExpression {
                                condition: cond.clone(),
                                if_true: lhs,
                                if_false: rhs,
                                span: Default::default(),
                                id: self.state.node_builder.next_id(),
                            }
                            .into();

                            let ty_id = self.state.types.intern(ty);
                            self.state.type_table.insert(identifier.id(), ty_id);
                            self.state.type_table.insert(expression.id(), ty_id);

                            let definition = self.state.assigner.simple_definition(
                                identifier,
                                expression,
                                self.state.node_builder.next_id(),
                            );

                            out.push(definition);
                            elements.push(Path::from(identifier).to_local().into());
                        }

                        let expr: Expression = TupleExpression {
                            elements,
                            span: Default::default(),
                            id: self.state.node_builder.next_id(),
                        }
                        .into();

                        let tuple_ty = self.state.types.intern(&TypeKind::Tuple(tuple_type.clone()));
                        self.state.type_table.insert(expr.id(), tuple_ty);

                        expr
                    }
                    (if_true, if_false) => {
                        ternary.if_true = if_true;
                        ternary.if_false = if_false;
                        Expression::Ternary(ternary)
                    }
                }
            }
            Expression::Tuple(mut tuple) => {
                for element in &mut tuple.elements {
                    let expr = std::mem::take(element);
                    *element = self.reconstruct_expr_into(expr, out);
                }
                tuple.into()
            }
            Expression::TupleAccess(access) => {
                let Expression::Path(path) = &access.tuple else {
                    panic!("SSA guarantees that subexpressions are identifiers or literals.");
                };

                match self
                    .tuples
                    .get(&path.identifier().name)
                    .and_then(|tuple_names| tuple_names.get(access.index.value()))
                {
                    Some(id) => Path::from(*id).to_local().into(),
                    None => {
                        if !matches!(
                            self.state.type_table.get(&path.id).map(|t| self.state.types.resolve(t)),
                            Some(TypeKind::Future(_))
                        ) {
                            panic!(
                                "Type checking guarantees that all tuple accesses are declared and indices are valid."
                            );
                        }

                        let index = Literal::integer(
                            IntegerType::U32,
                            access.index.to_string(),
                            access.span,
                            self.state.node_builder.next_id(),
                        );
                        self.state.type_table.insert(index.id(), Type::U32);

                        ArrayAccess {
                            array: path.clone().into(),
                            index: index.into(),
                            span: access.span,
                            id: access.id,
                        }
                        .into()
                    }
                }
            }
            Expression::Unary(mut unary) => {
                unary.receiver = self.reconstruct_expr_into(unary.receiver, out);
                Expression::Unary(unary)
            }
            Expression::Path(_) | Expression::Literal(_) | Expression::Unit(_) | Expression::Err(_) => input,
        }
    }

    fn reconstruct_type_in_place(&mut self, ty: &mut TypeKind, out: &mut Vec<Statement>) {
        match ty {
            TypeKind::Array(arr) => {
                self.reconstruct_type_in_place(&mut arr.element_type, out);
                let len = std::mem::take(&mut *arr.length);
                *arr.length = self.reconstruct_expr_into(len, out);
            }
            TypeKind::Composite(comp) => {
                for arg in &mut comp.const_arguments {
                    let expr = std::mem::take(arg);
                    *arg = self.reconstruct_expr_into(expr, out);
                }
            }
            _ => {}
        }
    }

    /// Reconstructs a single statement, appending any resulting statement(s) directly into `out`.
    fn reconstruct_stmt_into(&mut self, input: Statement, out: &mut Vec<Statement>) {
        match input {
            Statement::Assert(input) => self.reconstruct_assert_into(input, out),
            Statement::Assign(assign) => self.reconstruct_assign_into(*assign, out),
            Statement::Block(block) => {
                out.push(self.reconstruct_block_direct(block).into());
            }
            Statement::Conditional(input) => self.reconstruct_conditional_into(input, out),
            Statement::Const(mut decl) => {
                decl.value = self.reconstruct_expr_into(decl.value, out);
                out.push(decl.into());
            }
            Statement::Definition(def) => self.reconstruct_definition_into(def, out),
            Statement::Expression(mut stmt) => {
                stmt.expression = self.reconstruct_expr_into(stmt.expression, out);
                out.push(stmt.into());
            }
            Statement::Iteration(_) => {
                panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
            }
            Statement::Return(mut input) => {
                input.expression = self.reconstruct_expr_tuple_into(input.expression, out);
                out.push(input.into());
            }
        }
    }

    fn reconstruct_assert_into(&mut self, input: AssertStatement, out: &mut Vec<Statement>) {
        let AssertStatement { variant, span, id } = input;
        match variant {
            AssertVariant::Assert(expr) => {
                let expr = self.reconstruct_expr_into(expr, out);
                out.push(AssertStatement { variant: AssertVariant::Assert(expr), span, id }.into());
            }
            AssertVariant::AssertEq(left, right) => {
                let left = self.reconstruct_expr_tuple_into(left, out);
                let right = self.reconstruct_expr_tuple_into(right, out);

                match (left, right) {
                    (Expression::Tuple(tuple_left), Expression::Tuple(tuple_right)) => {
                        assert_eq!(tuple_left.elements.len(), tuple_right.elements.len());
                        out.reserve(tuple_left.elements.len());
                        for (left, right) in tuple_left.elements.into_iter().zip(tuple_right.elements) {
                            out.push(
                                AssertStatement { variant: AssertVariant::AssertEq(left, right), span, id }.into(),
                            );
                        }
                    }
                    (left, right) => {
                        out.push(AssertStatement { variant: AssertVariant::AssertEq(left, right), span, id }.into());
                    }
                }
            }
            AssertVariant::AssertNeq(left, right) => {
                let left = self.reconstruct_expr_tuple_into(left, out);
                let right = self.reconstruct_expr_tuple_into(right, out);

                match (left, right) {
                    (Expression::Tuple(tuple_left), Expression::Tuple(tuple_right)) => {
                        let predicate = self.reconstruct_tuple_comparison(
                            BinaryOperation::Neq,
                            &tuple_left.elements,
                            &tuple_right.elements,
                        );
                        out.push(AssertStatement { variant: AssertVariant::Assert(predicate), span, id }.into());
                    }
                    (left, right) => {
                        out.push(AssertStatement { variant: AssertVariant::AssertNeq(left, right), span, id }.into());
                    }
                }
            }
        }
    }

    fn reconstruct_conditional_into(&mut self, input: ConditionalStatement, out: &mut Vec<Statement>) {
        let mut cond_hoists = Vec::new();
        let condition = self.reconstruct_expr_into(input.condition, &mut cond_hoists);
        let then = self.reconstruct_block_direct(input.then);
        let otherwise = input.otherwise.map(|oth| Box::new(self.reconstruct_stmt_returning(*oth, out)));
        out.extend(cond_hoists);
        out.push(ConditionalStatement { condition, then, otherwise, ..input }.into());
    }

    fn reconstruct_stmt_returning(&mut self, input: Statement, out: &mut Vec<Statement>) -> Statement {
        match input {
            Statement::Block(block) => self.reconstruct_block_direct(block).into(),
            Statement::Conditional(input) => {
                let mut hoists = Vec::new();
                let condition = self.reconstruct_expr_into(input.condition, &mut hoists);
                let then = self.reconstruct_block_direct(input.then);
                let otherwise = input.otherwise.map(|oth| Box::new(self.reconstruct_stmt_returning(*oth, out)));
                out.extend(hoists);
                ConditionalStatement { condition, then, otherwise, ..input }.into()
            }
            other => {
                let mut stmts = Vec::new();
                self.reconstruct_stmt_into(other, &mut stmts);
                if stmts.len() == 1 {
                    stmts.pop().unwrap()
                } else {
                    out.extend(stmts);
                    Statement::dummy()
                }
            }
        }
    }

    fn reconstruct_assign_into(&mut self, mut assign: AssignStatement, out: &mut Vec<Statement>) {
        let value = self.reconstruct_expr_into(assign.value, out);

        if let Expression::Path(path) = &assign.place
            && let TypeKind::Tuple(..) = self
                .state
                .types
                .resolve(self.state.type_table.get(&value.id()).expect("Expressions should have types."))
        {
            // Case 1: assigning to a variable of tuple type.
            let identifiers = self.tuples.get(&path.identifier().name).expect("Tuple should have been encountered.");

            let Expression::Path(rhs) = value else {
                panic!("SSA should have ensured this is an identifier.");
            };

            let rhs_identifiers = self.tuples.get(&rhs.identifier().name).expect("Tuple should have been encountered.");

            out.reserve(identifiers.len());
            for (&identifier, &rhs_identifier) in identifiers.iter().zip_eq(rhs_identifiers) {
                out.push(
                    AssignStatement {
                        place: Path::from(identifier).to_local().into(),
                        value: Path::from(rhs_identifier).to_local().into(),
                        id: self.state.node_builder.next_id(),
                        span: Default::default(),
                    }
                    .into(),
                );
            }
            return;
        }

        // Case 2: assigning to a tuple member, like `x.2[i].member = rhs;`.
        assign.value = value;
        let mut place = &mut assign.place;

        loop {
            match place {
                Expression::TupleAccess(access) => {
                    let Expression::Path(path) = &access.tuple else {
                        panic!("SSA should have ensured this is an identifier.");
                    };

                    let tuple_ids =
                        self.tuples.get(&path.identifier().name).expect("Tuple should have been encountered.");

                    let identifier = tuple_ids[access.index.value()];

                    *place = Path::from(identifier).to_local().into();

                    out.push(assign.into());
                    return;
                }

                Expression::ArrayAccess(access) => {
                    place = &mut access.array;
                }

                Expression::MemberAccess(access) => {
                    place = &mut access.inner;
                }

                Expression::Path(..) => {
                    out.push(assign.into());
                    return;
                }

                _ => panic!("Type checking should have prevented this."),
            }
        }
    }

    fn reconstruct_definition_into(&mut self, definition: DefinitionStatement, out: &mut Vec<Statement>) {
        use DefinitionPlace::*;

        let make_identifiers = |slf: &mut Self, single: Symbol, count: usize| -> Vec<Identifier> {
            (0..count)
                .map(|i| {
                    Identifier::new(
                        slf.state.assigner.unique_symbol(format_args!("{single}#tuple{i}"), "$"),
                        slf.state.node_builder.next_id(),
                    )
                })
                .collect()
        };

        let value = self.reconstruct_expr_into(definition.value, out);
        let ty =
            self.state.types.resolve(self.state.type_table.get(&value.id()).expect("Expressions should have a type."));
        match (definition.place, value, ty) {
            (Single(identifier), Expression::Path(rhs), TypeKind::Tuple(tuple_type)) => {
                // We need to give the members new names, in case they are assigned to.
                let identifiers = make_identifiers(self, identifier.name, tuple_type.length());

                let rhs_identifiers = self.tuples.get(&rhs.identifier().name).unwrap();

                out.reserve(identifiers.len());
                for (identifier, rhs_identifier, ty) in izip!(&identifiers, rhs_identifiers, tuple_type.elements()) {
                    let type_node = TypeNode::new(&self.state.types, ty.clone(), Default::default());
                    self.state.type_table.insert(identifier.id(), type_node.ty());
                    out.push(
                        DefinitionStatement {
                            place: Single(*identifier),
                            type_: Some(type_node),
                            value: Expression::Path(Path::from(*rhs_identifier).to_local()),
                            span: Default::default(),
                            id: self.state.node_builder.next_id(),
                        }
                        .into(),
                    );
                }

                self.tuples.insert(identifier.name, identifiers);
            }
            (Single(identifier), Expression::Tuple(tuple), TypeKind::Tuple(tuple_type)) => {
                let identifiers = make_identifiers(self, identifier.name, tuple_type.length());

                out.reserve(identifiers.len());
                for (identifier, expr, ty) in izip!(&identifiers, tuple.elements, tuple_type.elements()) {
                    let type_node = TypeNode::new(&self.state.types, ty.clone(), Default::default());
                    self.state.type_table.insert(identifier.id(), type_node.ty());
                    out.push(
                        DefinitionStatement {
                            place: Single(*identifier),
                            type_: Some(type_node),
                            value: expr,
                            span: Default::default(),
                            id: self.state.node_builder.next_id(),
                        }
                        .into(),
                    );
                }

                self.tuples.insert(identifier.name, identifiers);
            }
            (
                Single(identifier),
                rhs @ (Expression::Call(..) | Expression::DynamicOp(..) | Expression::Intrinsic(..)),
                TypeKind::Tuple(tuple_type),
            ) => {
                let definition_stmt = self.assign_tuple(rhs, identifier.name);

                let Statement::Definition(DefinitionStatement {
                    place: DefinitionPlace::Multiple(identifiers), ..
                }) = &definition_stmt
                else {
                    panic!("assign_tuple creates `Multiple`.");
                };

                self.tuples.insert(identifier.name, identifiers.clone());

                for (identifier, ty) in identifiers.iter().zip(tuple_type.elements()) {
                    let ty_id = self.state.types.intern(ty);
                    self.state.type_table.insert(identifier.id(), ty_id);
                }

                out.push(definition_stmt);
            }
            (Multiple(identifiers), Expression::Tuple(tuple), TypeKind::Tuple(..)) => {
                out.reserve(identifiers.len());
                for (identifier, expr) in identifiers.into_iter().zip_eq(tuple.elements) {
                    out.push(
                        DefinitionStatement {
                            place: Single(identifier),
                            type_: None,
                            value: expr,
                            span: Default::default(),
                            id: self.state.node_builder.next_id(),
                        }
                        .into(),
                    );
                }
            }
            (Multiple(identifiers), Expression::Path(rhs), TypeKind::Tuple(..)) => {
                let rhs_identifiers =
                    self.tuples.get(&rhs.identifier().name).expect("We should have encountered this tuple by now");
                out.reserve(identifiers.len());
                for (identifier, rhs_identifier) in identifiers.into_iter().zip_eq(rhs_identifiers.iter()) {
                    out.push(
                        DefinitionStatement {
                            place: Single(identifier),
                            type_: None,
                            value: Expression::Path(Path::from(*rhs_identifier).to_local()),
                            span: Default::default(),
                            id: self.state.node_builder.next_id(),
                        }
                        .into(),
                    );
                }
            }
            (
                m @ Multiple(..),
                value @ (Expression::Call(..) | Expression::DynamicOp(..) | Expression::Intrinsic(..)),
                TypeKind::Tuple(..),
            ) => {
                out.push(
                    DefinitionStatement { place: m, type_: None, value, span: definition.span, id: definition.id }
                        .into(),
                );
            }
            (_, _, TypeKind::Tuple(..)) => {
                panic!("Expressions of tuple type can only be tuple literals, identifiers, or calls.");
            }
            (s @ Single(..), rhs, _) => {
                out.push(
                    DefinitionStatement {
                        place: s,
                        type_: None,
                        value: rhs,
                        span: Default::default(),
                        id: definition.id,
                    }
                    .into(),
                );
            }
            (Multiple(_), _, _) => panic!("A definition with multiple identifiers must have tuple type"),
        }
    }
}

impl AstReconstructor for DestructuringVisitor<'_> {
    type AdditionalInput = ();
    type AdditionalOutput = Vec<Statement>;

    fn interner(&self) -> &TypeInterner {
        &self.state.types
    }

    /// Reconstructs a binary expression, expanding equality and inequality over
    /// tuples into elementwise comparisons. When both sides are tuples and the
    /// operator is `==` or `!=`, it generates per-element comparisons and folds
    /// them with AND/OR; otherwise the expression is rebuilt normally.
    ///
    /// Example: `(a, b) == (c, d)` → `(a == c) && (b == d)`
    /// Example: `(a, b, c) != (x, y, z)` → `(a != x) || (b != y) || (c != z)`
    fn reconstruct_binary(
        &mut self,
        input: BinaryExpression,
        _additional: &Self::AdditionalInput,
    ) -> (Expression, Self::AdditionalOutput) {
        let mut statements = Vec::new();
        let expr = self.reconstruct_expr_into(input.into(), &mut statements);
        (expr, statements)
    }

    /// Replaces a tuple access expression with the appropriate expression.
    fn reconstruct_tuple_access(
        &mut self,
        input: TupleAccess,
        _additional: &(),
    ) -> (Expression, Self::AdditionalOutput) {
        let mut statements = Vec::new();
        let expr = self.reconstruct_expr_into(Expression::TupleAccess(Box::new(input)), &mut statements);
        (expr, statements)
    }

    /// If this is a ternary expression on tuples of length `n`, we'll need to change it into
    /// `n` ternary expressions on the members.
    fn reconstruct_ternary(
        &mut self,
        input: TernaryExpression,
        _additional: &(),
    ) -> (Expression, Self::AdditionalOutput) {
        let mut statements = Vec::new();
        let expr = self.reconstruct_expr_into(Expression::Ternary(Box::new(input)), &mut statements);
        (expr, statements)
    }

    /* Statements */
    /// Reconstructs assertions.
    ///
    /// Tuple equality requires every corresponding element to match, while tuple inequality
    /// requires at least one corresponding element to differ.
    fn reconstruct_assert(&mut self, input: AssertStatement) -> (Statement, Self::AdditionalOutput) {
        let mut out = Vec::new();
        self.reconstruct_assert_into(input, &mut out);
        if out.len() == 1 { (out.pop().unwrap(), Vec::new()) } else { (Statement::dummy(), out) }
    }

    /// Modify assignments to tuples to become assignments to the corresponding variables.
    fn reconstruct_assign(&mut self, assign: AssignStatement) -> (Statement, Self::AdditionalOutput) {
        let mut out = Vec::new();
        self.reconstruct_assign_into(assign, &mut out);
        if out.len() == 1 { (out.pop().unwrap(), Vec::new()) } else { (Statement::dummy(), out) }
    }

    fn reconstruct_block(&mut self, block: Block) -> (Block, Self::AdditionalOutput) {
        (self.reconstruct_block_direct(block), Vec::new())
    }

    fn reconstruct_conditional(&mut self, input: ConditionalStatement) -> (Statement, Self::AdditionalOutput) {
        let mut statements = Vec::new();
        let (condition, mut cond_stmts) = self.reconstruct_expression(input.condition, &());
        statements.append(&mut cond_stmts);
        let (then, mut then_stmts) = self.reconstruct_block(input.then);
        statements.append(&mut then_stmts);
        let otherwise = input.otherwise.map(|oth| {
            let (expr, mut oth_stmts) = self.reconstruct_statement(*oth);
            statements.append(&mut oth_stmts);
            Box::new(expr)
        });
        (ConditionalStatement { condition, then, otherwise, ..input }.into(), statements)
    }

    fn reconstruct_definition(&mut self, definition: DefinitionStatement) -> (Statement, Self::AdditionalOutput) {
        let mut out = Vec::new();
        self.reconstruct_definition_into(definition, &mut out);
        if out.len() == 1 { (out.pop().unwrap(), Vec::new()) } else { (Statement::dummy(), out) }
    }

    fn reconstruct_iteration(&mut self, _: IterationStatement) -> (Statement, Self::AdditionalOutput) {
        panic!("`IterationStatement`s should not be in the AST at this phase of compilation.");
    }

    fn reconstruct_return(&mut self, mut input: ReturnStatement) -> (Statement, Self::AdditionalOutput) {
        let mut statements = Vec::new();
        input.expression = self.reconstruct_expr_into(input.expression, &mut statements);
        (input.into(), statements)
    }
}
