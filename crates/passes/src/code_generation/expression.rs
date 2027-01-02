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

use leo_span::sym;

use leo_ast::{
    ArrayAccess, ArrayExpression, BinaryExpression, BinaryOperation, CallExpression, CastExpression,
    CompositeExpression, CompositeType, DynamicOpExpression, DynamicOpKind, Expression, FromStrRadix, IntegerType,
    Interface, Intrinsic, IntrinsicExpression, Literal, LiteralVariant, Location, MemberAccess, NetworkName, Node,
    NodeID, Path, ProgramId, RepeatExpression, TernaryExpression, TupleExpression, Type, TypeKind, UnaryExpression,
    UnaryOperation, Variant,
};
use snarkvm::{
    prelude::{MainnetV0, TestnetV0},
    synthesizer::program::SerializeVariant,
};

use anyhow::bail;

/// Parse an integer literal string (decimal, `0x`, `0o`, `0b`, optional `-` prefix for signed types,
/// optional `_` digit separators) without allocating a temporary `String` for stripping underscores.
#[inline]
fn parse_integer_literal<T: FromStrRadix>(s: &str) -> T {
    if !s.as_bytes().contains(&b'_') {
        return T::from_str_by_radix(s).unwrap();
    }

    // Strip underscores into a stack buffer; fall back to heap only for extraordinarily long literals.
    let bytes = s.as_bytes();
    if bytes.len() <= 160 {
        let mut buf = [0u8; 160];
        let mut len = 0usize;
        for &b in bytes {
            if b != b'_' {
                buf[len] = b;
                len += 1;
            }
        }
        // Removing ASCII b'_' from a valid UTF-8 &str preserves valid UTF-8.
        let cleaned = std::str::from_utf8(&buf[..len]).unwrap();
        T::from_str_by_radix(cleaned).unwrap()
    } else {
        let cleaned = s.replace('_', "");
        T::from_str_by_radix(&cleaned).unwrap()
    }
}

/// Normalize a literal string (address, field, group, scalar, signature) by stripping leading zeros
/// while preserving any leading `-` sign, without `format!` overhead.
#[inline]
fn prepare_literal(s: &str) -> String {
    let (neg, rest) = match s.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", s),
    };
    let rest = rest.trim_start_matches('0');
    let rest = if rest.is_empty() { "0" } else { rest };

    if neg.is_empty() && rest.len() == s.len() {
        return s.to_owned();
    }
    let mut out = String::with_capacity(neg.len() + rest.len());
    out.push_str(neg);
    out.push_str(rest);
    out
}

/// Implement the necessary methods to visit nodes in the AST.
impl CodeGeneratingVisitor<'_> {
    #[allow(dead_code)]
    pub fn visit_expression(&mut self, input: &Expression) -> (Option<AleoExpr>, Vec<AleoStmt>) {
        let mut statements = Vec::new();
        let expr = self.visit_expression_into(input, &mut statements);
        (expr, statements)
    }

    pub fn visit_expression_into(&mut self, input: &Expression, out: &mut Vec<AleoStmt>) -> Option<AleoExpr> {
        let is_empty_type =
            self.state.type_table.get(&input.id()).is_some_and(|ty| self.state.types.resolve(ty).is_empty());

        // Short-circuit before recursively traversing the subtree in `is_pure` for non-empty types.
        if is_empty_type
            && input.is_pure(&|id| {
                self.state.types.resolve(self.state.type_table.get(&id).expect("Types should be resolved by now."))
            })
        {
            // ignore expression
            return None;
        }

        match input {
            Expression::ArrayAccess(expr) => Some(self.visit_array_access_into(expr, out)),
            Expression::MemberAccess(expr) => Some(self.visit_member_access_into(expr, out)),
            Expression::Path(expr) => Some(self.visit_path(expr)),
            Expression::Literal(expr) => Some(self.visit_value(expr)),

            Expression::Array(expr) => Some(self.visit_array_into(expr, out)),
            Expression::Binary(expr) => Some(self.visit_binary_into(expr, out)),
            Expression::Call(expr) => Some(self.visit_call_into(expr, out)),
            Expression::Cast(expr) => Some(self.visit_cast_into(expr, out)),
            Expression::Composite(expr) => Some(self.visit_composite_init_into(expr, out)),
            Expression::Repeat(expr) => Some(self.visit_repeat_into(expr, out)),
            Expression::Ternary(expr) => Some(self.visit_ternary_into(expr, out)),
            Expression::Tuple(expr) => Some(self.visit_tuple_into(expr, out)),
            Expression::Unary(expr) => Some(self.visit_unary_into(expr, out)),

            Expression::Intrinsic(expr) => self.visit_intrinsic_into(expr, out),

            Expression::DynamicOp(expr) => Some(self.visit_dynamic_op_into(expr, out)),
            Expression::Async(..) => {
                panic!("`AsyncExpression`s should not be in the AST at this phase of compilation.")
            }
            Expression::Err(..) => panic!("`ErrExpression`s should not be visited during code generation."),
            Expression::TupleAccess(..) => panic!("Tuple accesses should not appear in the AST at this point."),
            Expression::Unit(..) => panic!("`UnitExpression`s should not be visited during code generation."),
        }
    }

    fn visit_path(&mut self, input: &Path) -> AleoExpr {
        let program = self.program_id.unwrap().as_symbol();
        if let Some(name) = input.try_local_symbol() {
            // If the path points to a local symbol, look for the corresponding variable in `self.variable_mapping`
            self.variable_mapping.get(&name).expect("guaranteed by pass pipeline.").clone()
        } else if let Some(location) = input.try_global_location() {
            // If the path points to a global symbol, look for the corresponding variable in `self.global_mapping`
            let name = self.global_mapping.get(location).expect("guaranteed by pass pipeline.");
            if program == location.program {
                // Do not prefix with the program name if we're in the same program as the program containing
                // the global variable.
                AleoExpr::RawName(name.clone())
            } else {
                let prog_str = location.program.to_string();
                let mut raw = String::with_capacity(prog_str.len() + 1 + name.len());
                raw.push_str(&prog_str);
                raw.push('/');
                raw.push_str(name);
                AleoExpr::RawName(raw)
            }
        } else {
            panic!("path must be resolved by now.")
        }
    }

    fn visit_value(&mut self, input: &Literal) -> AleoExpr {
        // AVM can only parse decimal numbers.
        match &input.variant {
            LiteralVariant::Unsuffixed(value) => {
                // For unsuffixed literals, consult the `type_table` for their types. The type checker
                // ensures that their type can only be `Integer`, `Field`, `Group`, or `Scalar`.
                match self.state.type_table.get(&input.id).map(|t| self.state.types.resolve(t)) {
                    Some(TypeKind::Integer(int_ty)) => Self::visit_integer_literal(int_ty, value),
                    Some(TypeKind::Field) => AleoExpr::Field(prepare_literal(value)),
                    Some(TypeKind::Group) => AleoExpr::Group(prepare_literal(value)),
                    Some(TypeKind::Scalar) => AleoExpr::Scalar(prepare_literal(value)),
                    _ => panic!(
                        "Unexpected type for unsuffixed integer literal. This should have been caught by the type checker"
                    ),
                }
            }
            LiteralVariant::Identifier(val) => AleoExpr::Identifier(val.clone()),
            LiteralVariant::Address(val) => AleoExpr::Address(prepare_literal(val)),
            LiteralVariant::Boolean(val) => AleoExpr::Bool(*val),
            LiteralVariant::Field(val) => AleoExpr::Field(prepare_literal(val)),
            LiteralVariant::Group(val) => AleoExpr::Group(prepare_literal(val)),
            LiteralVariant::Integer(itype, val) => Self::visit_integer_literal(*itype, val),
            LiteralVariant::Scalar(val) => AleoExpr::Scalar(prepare_literal(val)),
            LiteralVariant::Signature(val) => AleoExpr::Signature(prepare_literal(val)),
            LiteralVariant::String(val) => AleoExpr::String(val.clone()),
            LiteralVariant::None => {
                panic!("This literal variant should no longer exist at code generation")
            }
        }
    }

    #[inline]
    fn visit_integer_literal(itype: IntegerType, val: &str) -> AleoExpr {
        match itype {
            IntegerType::U8 => AleoExpr::U8(parse_integer_literal::<u8>(val)),
            IntegerType::U16 => AleoExpr::U16(parse_integer_literal::<u16>(val)),
            IntegerType::U32 => AleoExpr::U32(parse_integer_literal::<u32>(val)),
            IntegerType::U64 => AleoExpr::U64(parse_integer_literal::<u64>(val)),
            IntegerType::U128 => AleoExpr::U128(parse_integer_literal::<u128>(val)),
            IntegerType::I8 => AleoExpr::I8(parse_integer_literal::<i8>(val)),
            IntegerType::I16 => AleoExpr::I16(parse_integer_literal::<i16>(val)),
            IntegerType::I32 => AleoExpr::I32(parse_integer_literal::<i32>(val)),
            IntegerType::I64 => AleoExpr::I64(parse_integer_literal::<i64>(val)),
            IntegerType::I128 => AleoExpr::I128(parse_integer_literal::<i128>(val)),
        }
    }

    fn visit_binary_into(&mut self, input: &BinaryExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let left = self.visit_expression_into(&input.left, out);
        let right = self.visit_expression_into(&input.right, out);

        let (left, right) = match (left, right) {
            (Some(l), Some(r)) => (l, r),
            (None, None) => {
                // Both operands are Unit type. Only equality comparisons are valid; the result is constant.
                return match input.op {
                    BinaryOperation::Eq => AleoExpr::Bool(true),
                    BinaryOperation::Neq => AleoExpr::Bool(false),
                    _ => panic!("Non-equality binary operations cannot have Unit-type operands."),
                };
            }
            _ => panic!("Both operands of a binary expression must have the same type."),
        };

        let dest_reg = self.next_register();

        let binary_instruction = match input.op {
            BinaryOperation::Add => AleoStmt::Add(left, right, dest_reg.clone()),
            BinaryOperation::AddWrapped => AleoStmt::AddWrapped(left, right, dest_reg.clone()),
            BinaryOperation::And | BinaryOperation::BitwiseAnd => AleoStmt::And(left, right, dest_reg.clone()),
            BinaryOperation::Div => AleoStmt::Div(left, right, dest_reg.clone()),
            BinaryOperation::DivWrapped => AleoStmt::DivWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Eq => AleoStmt::Eq(left, right, dest_reg.clone()),
            BinaryOperation::Gte => AleoStmt::Gte(left, right, dest_reg.clone()),
            BinaryOperation::Gt => AleoStmt::Gt(left, right, dest_reg.clone()),
            BinaryOperation::Lte => AleoStmt::Lte(left, right, dest_reg.clone()),
            BinaryOperation::Lt => AleoStmt::Lt(left, right, dest_reg.clone()),
            BinaryOperation::Mod => AleoStmt::Mod(left, right, dest_reg.clone()),
            BinaryOperation::Mul => AleoStmt::Mul(left, right, dest_reg.clone()),
            BinaryOperation::MulWrapped => AleoStmt::MulWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Nand => AleoStmt::Nand(left, right, dest_reg.clone()),
            BinaryOperation::Neq => AleoStmt::Neq(left, right, dest_reg.clone()),
            BinaryOperation::Nor => AleoStmt::Nor(left, right, dest_reg.clone()),
            BinaryOperation::Or | BinaryOperation::BitwiseOr => AleoStmt::Or(left, right, dest_reg.clone()),
            BinaryOperation::Pow => AleoStmt::Pow(left, right, dest_reg.clone()),
            BinaryOperation::PowWrapped => AleoStmt::PowWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Rem => AleoStmt::Rem(left, right, dest_reg.clone()),
            BinaryOperation::RemWrapped => AleoStmt::RemWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Shl => AleoStmt::Shl(left, right, dest_reg.clone()),
            BinaryOperation::ShlWrapped => AleoStmt::ShlWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Shr => AleoStmt::Shr(left, right, dest_reg.clone()),
            BinaryOperation::ShrWrapped => AleoStmt::ShrWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Sub => AleoStmt::Sub(left, right, dest_reg.clone()),
            BinaryOperation::SubWrapped => AleoStmt::SubWrapped(left, right, dest_reg.clone()),
            BinaryOperation::Xor => AleoStmt::Xor(left, right, dest_reg.clone()),
        };

        out.push(binary_instruction);
        AleoExpr::Reg(dest_reg)
    }

    fn visit_cast_into(&mut self, input: &CastExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let operand = self.visit_expression_into(&input.expression, out);
        let operand = operand.expect("Trying to cast an empty expression");

        // if the source already has the target type, reuse its operand directly instead of emitting a no-op cast.
        let cast_ty = self.state.types.intern(input.type_.kind());
        if self.state.type_table.get(&input.expression.id()) == Some(cast_ty) {
            return operand;
        }

        // Construct the destination register.
        let dest_reg = self.next_register();
        let cast_instruction = AleoStmt::Cast(operand, dest_reg.clone(), self.visit_type(input.type_.kind()));
        out.push(cast_instruction);

        AleoExpr::Reg(dest_reg)
    }

    fn aggregate_operand(&mut self, operand: AleoExpr, out: &mut Vec<AleoStmt>) -> AleoExpr {
        // Outside finalize, snarkVM rejects generator operands in aggregate casts.
        if operand.is_generator_operand() && !self.variant.unwrap().is_finalize() {
            let dest = self.next_register();
            out.push(AleoStmt::Cast(operand, dest.clone(), AleoType::Group));
            AleoExpr::Reg(dest)
        } else {
            operand
        }
    }

    fn visit_array_into(&mut self, input: &ArrayExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let mut operands = Vec::with_capacity(input.elements.len());
        for expr in &input.elements {
            if let Some(operand) = self.visit_expression_into(expr, out) {
                operands.push(self.aggregate_operand(operand, out));
            }
        }

        // Construct the destination register.
        let destination_register = self.next_register();

        // Get the array type.
        let Some(array_type @ TypeKind::Array(..)) =
            self.state.type_table.get(&input.id).map(|t| self.state.types.resolve(t))
        else {
            panic!("All types should be known at this phase of compilation");
        };
        let array_type: AleoType = self.visit_type(&array_type);

        out.push(AleoStmt::Cast(AleoExpr::Tuple(operands), destination_register.clone(), array_type));

        AleoExpr::Reg(destination_register)
    }

    fn visit_unary_into(&mut self, input: &UnaryExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let operand = self.visit_expression_into(&input.receiver, out);
        let operand = operand.expect("Trying to operate on an empty value");

        let dest_reg = self.next_register();

        // Note that non-empty suffixes must be preceded by a space.
        let unary_instruction = match input.op {
            UnaryOperation::Abs => AleoStmt::Abs(operand, dest_reg.clone()),
            UnaryOperation::AbsWrapped => AleoStmt::AbsW(operand, dest_reg.clone()),
            UnaryOperation::Double => AleoStmt::Double(operand, dest_reg.clone()),
            UnaryOperation::Inverse => AleoStmt::Inv(operand, dest_reg.clone()),
            UnaryOperation::Not => AleoStmt::Not(operand, dest_reg.clone()),
            UnaryOperation::Negate => AleoStmt::Neg(operand, dest_reg.clone()),
            UnaryOperation::Square => AleoStmt::Square(operand, dest_reg.clone()),
            UnaryOperation::SquareRoot => AleoStmt::Sqrt(operand, dest_reg.clone()),
            UnaryOperation::ToXCoordinate => AleoStmt::Cast(operand, dest_reg.clone(), AleoType::GroupX),
            UnaryOperation::ToYCoordinate => AleoStmt::Cast(operand, dest_reg.clone(), AleoType::GroupY),
        };

        out.push(unary_instruction);
        AleoExpr::Reg(dest_reg)
    }

    fn visit_ternary_into(&mut self, input: &TernaryExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let cond = self.visit_expression_into(&input.condition, out);
        let if_true = self.visit_expression_into(&input.if_true, out);
        let if_false = self.visit_expression_into(&input.if_false, out);
        let cond = cond.expect("Trying to build a ternary with an empty expression.");
        let if_true = if_true.expect("Trying to build a ternary with an empty expression.");
        let if_false = if_false.expect("Trying to build a ternary with an empty expression.");

        let dest_reg = self.next_register();
        out.push(AleoStmt::Ternary(cond, if_true, if_false, dest_reg.clone()));

        AleoExpr::Reg(dest_reg)
    }

    fn visit_composite_init_into(&mut self, input: &CompositeExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        // Lookup struct or record.
        let composite_location = input.path.expect_global_location();
        let program = composite_location.program;
        let this_program_name = self.program_id.unwrap().as_symbol();
        let composite_type = if let Some(is_record) = self.composite_mapping.get(composite_location) {
            if *is_record {
                // record.private;
                let [record_name] = &composite_location.path[..] else {
                    panic!("Absolute paths to records can only have a single segment at this stage.")
                };
                AleoType::Record { name: record_name.to_string(), program: None }
            } else {
                // foo; // no visibility for structs
                let struct_name = self.legalize_composite_name(composite_location);
                if program == this_program_name || self.state.symbol_table.is_library(program) {
                    // Library composites are inlined, so emit without program qualifier.
                    AleoType::Ident { name: struct_name }
                } else {
                    AleoType::Location { program: program.to_string(), name: struct_name }
                }
            }
        } else {
            panic!("All composite types should be known at this phase of compilation")
        };

        // Visit each composite member and accumulate instructions from expressions.
        let mut operands = Vec::with_capacity(input.members.len());
        for member in &input.members {
            let operand = if let Some(expr) = member.expression.as_ref() {
                let Some(operand) = self.visit_expression_into(expr, out) else {
                    continue;
                };
                operand
            } else {
                self.visit_path(&Path::from(member.identifier).to_local())
            };
            operands.push(self.aggregate_operand(operand, out));
        }

        // Push destination register to composite init instruction.
        let dest_reg = self.next_register();
        out.push(AleoStmt::Cast(AleoExpr::Tuple(operands), dest_reg.clone(), composite_type));

        AleoExpr::Reg(dest_reg)
    }

    fn visit_array_access_into(&mut self, input: &ArrayAccess, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let array_operand = self.visit_expression_into(&input.array, out);
        let mut array_operand = array_operand.expect("Trying to access an element of an empty expression.");

        // snarkVM can index a register but not a checksum operand. Wrap the checksum
        // in a one-element array so the cast can take the whole checksum as input.
        if matches!(array_operand, AleoExpr::Checksum(_)) {
            let ty = self.state.types.resolve(self.state.type_table.get(&input.array.id()).unwrap());
            let wrapper = AleoType::Array { inner: Box::new(self.visit_type(&ty)), len: 1 };
            let dest = self.next_register();
            out.push(AleoStmt::Cast(array_operand, dest.clone(), wrapper));
            array_operand = AleoExpr::ArrayAccess(Box::new(AleoExpr::Reg(dest)), Box::new(AleoExpr::U32(0)));
        }

        assert!(
            matches!(
                self.state.type_table.get(&input.index.id()).map(|t| self.state.types.resolve(t)),
                Some(TypeKind::Integer(_))
            ),
            "unexpected type for for array index. This should have been caught by the type checker."
        );

        let index_operand = match &input.index {
            Expression::Literal(Literal {
                variant: LiteralVariant::Integer(_, s) | LiteralVariant::Unsuffixed(s),
                ..
            }) => AleoExpr::U32(parse_integer_literal::<u32>(s)),
            _ => panic!("Array indices must be integer literals"),
        };

        AleoExpr::ArrayAccess(Box::new(array_operand), Box::new(index_operand))
    }

    fn visit_member_access_into(&mut self, input: &MemberAccess, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let inner_expr = self.visit_expression_into(&input.inner, out);
        let inner_expr = inner_expr.expect("Trying to access a member of an empty expression.");

        // Check if the inner expression is a dyn record.
        let inner_type = self.state.type_table.get(&input.inner.id());
        if inner_type == Some(Type::DYN_RECORD) && input.name.name != sym::owner {
            // Non-owner field access on dyn record: emit get.record.dynamic.
            let result_type =
                self.state.types.resolve(self.state.type_table.get(&input.id).expect("Type should be resolved."));
            let dest_reg = self.next_register();
            let aleo_type = self.visit_type(&result_type);
            out.push(AleoStmt::GetRecordDynamic(inner_expr, input.name.to_string(), dest_reg.clone(), aleo_type));
            return AleoExpr::Reg(dest_reg);
        }

        // Regular member access (or .owner on dyn record).
        AleoExpr::MemberAccess(Box::new(inner_expr), input.name.to_string())
    }

    fn visit_repeat_into(&mut self, input: &RepeatExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let operand = self.visit_expression_into(&input.expr, out);
        let operand = operand.expect("Trying to repeat an empty expression");
        let operand = self.aggregate_operand(operand, out);

        let count = input.count.as_u32().expect("repeat count should be known at this point");

        let expression_operands = std::iter::repeat_n(operand, count as usize).collect::<Vec<_>>();

        // Construct the destination register.
        let dest_reg = self.next_register();

        // Get the array type.
        let Some(array_type @ TypeKind::Array(..)) =
            self.state.type_table.get(&input.id).map(|t| self.state.types.resolve(t))
        else {
            panic!("All types should be known at this phase of compilation");
        };
        let array_type = self.visit_type(&array_type);

        out.push(AleoStmt::Cast(AleoExpr::Tuple(expression_operands), dest_reg.clone(), array_type));

        AleoExpr::Reg(dest_reg)
    }

    fn visit_intrinsic_into(&mut self, input: &IntrinsicExpression, out: &mut Vec<AleoStmt>) -> Option<AleoExpr> {
        let intrinsic = Intrinsic::from_symbol(input.name, &input.type_parameters)
            .expect("All core functions should be known at this phase of compilation");

        // Dynamic dispatch intrinsics have custom code generation.
        match &intrinsic {
            Intrinsic::DynamicCall => return self.generate_dynamic_call_intrinsic_into(input, out),
            Intrinsic::DynamicContains | Intrinsic::DynamicGet | Intrinsic::DynamicGetOrUse => {
                return self.generate_dynamic_mapping_op_into(intrinsic, input, out);
            }
            _ => {}
        }

        // Visit each function argument and accumulate instructions from expressions.
        let mut arguments = Vec::with_capacity(input.arguments.len());
        for argument in &input.arguments {
            if let Some(arg_expr) = self.visit_expression_into(argument, out) {
                arguments.push((arg_expr, argument.id()));
            }
        }

        self.generate_intrinsic_into(intrinsic, &arguments, out)
    }

    fn visit_call_into(&mut self, input: &CallExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let function_location = input.function.expect_global_location();
        let caller_program = self.program_id.expect("Calls only appear within programs.").as_symbol();
        let callee_program = function_location.program;
        let func_symbol = self
            .state
            .symbol_table
            .lookup_function(caller_program, function_location)
            .expect("Type checking guarantees functions exist");

        let mut arguments = Vec::with_capacity(input.arguments.len());
        for argument in &input.arguments {
            if let Some(arg) = self.visit_expression_into(argument, out) {
                arguments.push(arg);
            }
        }

        // Initialize storage for the destination registers with exact capacity.
        let is_finalize = func_symbol.function.variant == Variant::Finalize;
        let base_dest_len = match &func_symbol.function.output_type {
            t if t.is_empty() => 0,
            TypeKind::Tuple(tuple) => match tuple.length() {
                0 | 1 => panic!("Parsing guarantees that a tuple type has at least two elements"),
                len => len,
            },
            _ => 1,
        };
        let total_dests = base_dest_len + usize::from(is_finalize);
        let mut destinations = Vec::with_capacity(total_dests);
        for _ in 0..total_dests {
            destinations.push(self.next_register());
        }

        // Resolve the callee's name as it should appear in Aleo bytecode. Entry-point names are
        // always legal Leo identifiers; closure callees can carry monomorphized names like
        // `foo::[5u32]` that need to be legalized. Same rule applies whether the call is
        // same-program or cross-program.
        let resource_name = || match func_symbol.function.variant {
            Variant::EntryPoint => input.function.identifier().to_string(),
            _ => Self::legalize_path(&function_location.path)
                .expect("type checking guarantees the callee path is legalizable"),
        };

        let dest_exprs = destinations.iter().cloned().map(AleoExpr::Reg).collect();
        let call_instruction = if caller_program != callee_program {
            // All external functions must be defined as stubs.
            assert!(
                self.program.stubs.get(&callee_program).is_some(),
                "Type checking guarantees that imported and stub programs are present."
            );
            let prog_str = callee_program.to_string();
            let res = resource_name();
            let mut full = String::with_capacity(prog_str.len() + 1 + res.len());
            full.push_str(&prog_str);
            full.push('/');
            full.push_str(&res);
            AleoStmt::Call(full, arguments, destinations)
        } else if is_finalize {
            AleoStmt::Async(self.current_function.unwrap().identifier.to_string(), arguments, destinations)
        } else {
            AleoStmt::Call(resource_name(), arguments, destinations)
        };

        // Push the call instruction to the list of instructions.
        out.push(call_instruction);

        // Return the output operands.
        AleoExpr::Tuple(dest_exprs)
    }

    /// Looks up the interface declared in a dynamic op from the symbol table.
    ///
    /// Panics if the interface type is not a composite or the symbol table entry is missing (both
    /// are guaranteed by the type checker).
    fn lookup_dynamic_op_interface<'a>(&self, input: &'a DynamicOpExpression) -> (&'a Location, Interface) {
        let caller_program = self.program_id.expect("Dynamic ops only appear within programs.").as_symbol();
        let TypeKind::Composite(CompositeType { path: interface_path, .. }) = &input.interface else {
            panic!("Dynamic ops can only be done over interface types, got `{}`", input.interface);
        };
        let interface_location = interface_path.try_global_location().expect("Should be resolved by now.");
        let interface = self
            .state
            .symbol_table
            .lookup_interface(caller_program, interface_location)
            .expect("Type checking guarantees interface exists")
            .clone();
        (interface_location, interface)
    }

    /// Emits code for the PROG and NET operands shared by all dynamic instructions.
    fn emit_prog_net(&mut self, input: &DynamicOpExpression, out: &mut Vec<AleoStmt>) -> (AleoExpr, AleoExpr) {
        let prog = self.visit_expression_into(&input.target_program, out);
        let prog = prog.expect("Target must produce a value.");
        let net = if let Some(network) = &input.network {
            let net_expr = self.visit_expression_into(network, out);
            net_expr.expect("Network must produce a value.")
        } else {
            AleoExpr::RawName("'aleo'".to_string())
        };
        (prog, net)
    }

    fn visit_dynamic_op_into(&mut self, input: &DynamicOpExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        match &input.kind {
            DynamicOpKind::Call { .. } => self.visit_dynamic_function_call_into(input, out),
            DynamicOpKind::Op { .. } => self.visit_dynamic_mapping_op_into(input, out),
            DynamicOpKind::Read { .. } => {
                panic!("`DynamicOpKind::Read` should be lowered by `StorageLowering` before code generation.")
            }
        }
    }

    /// Generates code for `Interface@(target)::mapping.op(args)`.
    ///
    /// `StorageLowering` has already converted `storage` sugar (bare singleton reads, vector
    /// `.get` / `.len`) into intrinsic forms, so every surviving `DynamicOpKind::Op` targets a
    /// mapping declared on the interface and `op` is one of `get`, `get_or_use`, `contains`.
    fn visit_dynamic_mapping_op_into(&mut self, input: &DynamicOpExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let DynamicOpKind::Op { member, op, arguments } = &input.kind else {
            panic!("visit_dynamic_mapping_op expects a DynamicOpKind::Op");
        };
        let op_name = op.name;

        let (_, interface) = self.lookup_dynamic_op_interface(input);
        let mapping_proto = interface
            .mappings
            .iter()
            .find(|m| m.identifier.name == member.name)
            .expect("StorageLowering guarantees only mapping ops reach codegen");

        let (prog, net) = self.emit_prog_net(input, out);
        let mapping = AleoExpr::RawName(format!("'{}'", member.name));

        let key = self.visit_expression_into(&arguments[0], out).expect("Key must produce a value.");

        let dest = self.next_register();
        let stmt = if op_name == sym::contains {
            AleoStmt::ContainsDynamic(prog, net, mapping, key, dest.clone())
        } else if op_name == sym::get {
            let value_ty = self.visit_type(&mapping_proto.value_type);
            AleoStmt::GetDynamic(prog, net, mapping, key, dest.clone(), value_ty)
        } else {
            debug_assert_eq!(op_name, sym::get_or_use);
            let default = self.visit_expression_into(&arguments[1], out).expect("Default must produce a value.");
            let value_ty = self.visit_type(&mapping_proto.value_type);
            AleoStmt::GetOrUseDynamic(prog, net, mapping, key, default, dest.clone(), value_ty)
        };
        out.push(stmt);

        AleoExpr::Reg(dest)
    }

    /// Generates code for `Interface@(target)::func(args)`.
    fn visit_dynamic_function_call_into(&mut self, input: &DynamicOpExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let DynamicOpKind::Call { function, arguments } = &input.kind else {
            panic!("visit_dynamic_function_call expects a DynamicOpKind::Call");
        };

        let (interface_location, interface) = self.lookup_dynamic_op_interface(input);

        let (_, func_proto) = interface
            .functions
            .iter()
            .find(|(name, _)| *name == function.name)
            .expect("Type checking guarantees function exists in interface");

        let (prog, net) = self.emit_prog_net(input, out);

        // FUN operand: the function name as an identifier literal.
        let fun = AleoExpr::RawName(format!("'{}'", function.name));

        // Codegen arguments.
        let mut arg_exprs = Vec::with_capacity(arguments.len());
        for argument in arguments {
            if let Some(argument) = self.visit_expression_into(argument, out) {
                arg_exprs.push(argument);
            }
        }

        // Determine input types from the function prototype.
        // call.dynamic requires explicit visibility on every type; default Mode::None to Private.
        // Record types must become `dynamic.record` in the bytecode.
        let input_types: Vec<(AleoType, Option<AleoVisibility>)> = func_proto
            .input
            .iter()
            .map(|inp| {
                let viz = AleoVisibility::maybe_from(inp.mode()).or(Some(AleoVisibility::Private));
                self.dynamic_call_input_type(inp.type_.kind(), viz, Some((interface_location, &interface)))
            })
            .collect();

        // Allocate output registers.
        let num_destinations = match &func_proto.output_type {
            t if t.is_empty() => 0,
            TypeKind::Tuple(tuple) => match tuple.length() {
                0 | 1 => panic!("Parsing guarantees that a tuple type has at least two elements"),
                len => len,
            },
            _ => 1,
        };
        let destinations: Vec<AleoReg> = (0..num_destinations).map(|_| self.next_register()).collect();

        // Determine output types from the function prototype.
        // call.dynamic requires explicit visibility on every type; default Mode::None to Private.
        let output_types: Vec<(AleoType, Option<AleoVisibility>)> = func_proto
            .output
            .iter()
            .map(|out| {
                self.dynamic_call_output_type(out.type_.kind(), out.mode, Some((interface_location, &interface)))
            })
            .collect();

        let dest_exprs: Vec<AleoExpr> = destinations.iter().cloned().map(AleoExpr::Reg).collect();

        out.push(AleoStmt::CallDynamic(prog, net, fun, arg_exprs, input_types, destinations, output_types));

        AleoExpr::Tuple(dest_exprs)
    }

    /// Generates code for `_dynamic_call` intrinsic.
    fn generate_dynamic_call_intrinsic_into(
        &mut self,
        input: &IntrinsicExpression,
        out: &mut Vec<AleoStmt>,
    ) -> Option<AleoExpr> {
        // Codegen all arguments.
        let mut args: Vec<AleoExpr> = Vec::with_capacity(input.arguments.len());
        for argument in &input.arguments {
            if let Some(expr) = self.visit_expression_into(argument, out) {
                args.push(expr);
            }
        }

        // First 3 args are program, network, function operands.
        debug_assert!(args.len() >= 3, "Type checking guarantees at least 3 arguments for _dynamic_call");
        let mut args_iter = args.into_iter();
        let prog = args_iter.next().unwrap();
        let net = args_iter.next().unwrap();
        let fun = args_iter.next().unwrap();
        let call_args: Vec<AleoExpr> = args_iter.collect();

        // Determine input types. If the user provided explicit input_types annotations,
        // use those (with their visibility modes). Otherwise fall back to the type table
        // and default to Private. Record types must become `dynamic.record` in the bytecode.
        let input_types: Vec<(AleoType, Option<AleoVisibility>)> = if !input.input_types.is_empty() {
            input
                .input_types
                .iter()
                .map(|(mode, type_, _)| {
                    let viz = AleoVisibility::maybe_from(*mode).or(Some(AleoVisibility::Private));
                    self.dynamic_call_input_type(type_, viz, None)
                })
                .collect()
        } else {
            // No explicit input annotations — infer types from the type table, default to Private.
            input
                .arguments
                .iter()
                .skip(3)
                .map(|arg| {
                    let ty = self.state.types.resolve(
                        self.state
                            .type_table
                            .get(&arg.id())
                            .expect("Type checking guarantees argument types are in the type table"),
                    );
                    let viz = Some(AleoVisibility::Private);
                    self.dynamic_call_input_type(&ty, viz, None)
                })
                .collect()
        };

        // Allocate output registers.
        // Unit returns are already filtered at parse time — return_types never contains Unit.
        let mut destinations = Vec::with_capacity(input.return_types.len());
        for _ in &input.return_types {
            destinations.push(self.next_register());
        }

        // Determine output types with visibility annotations.
        let output_types: Vec<(AleoType, Option<AleoVisibility>)> = input
            .return_types
            .iter()
            .map(|(mode, type_, _)| self.dynamic_call_output_type(type_, *mode, None))
            .collect();

        let dest_expr = if destinations.is_empty() {
            None
        } else {
            Some(AleoExpr::Tuple(destinations.iter().cloned().map(AleoExpr::Reg).collect()))
        };

        out.push(AleoStmt::CallDynamic(prog, net, fun, call_args, input_types, destinations, output_types));

        dest_expr
    }

    /// Generates code for `_dynamic_contains`, `_dynamic_get`, `_dynamic_get_or_use` intrinsics.
    fn generate_dynamic_mapping_op_into(
        &mut self,
        intrinsic: Intrinsic,
        input: &IntrinsicExpression,
        out: &mut Vec<AleoStmt>,
    ) -> Option<AleoExpr> {
        // Codegen all arguments.
        let mut args: Vec<AleoExpr> = Vec::with_capacity(input.arguments.len());
        for argument in &input.arguments {
            if let Some(expr) = self.visit_expression_into(argument, out) {
                args.push(expr);
            }
        }

        let mut args_iter = args.into_iter();
        let prog = args_iter.next().unwrap();
        let net = args_iter.next().unwrap();
        let mapping = args_iter.next().unwrap();
        let key = args_iter.next().unwrap();

        let dest = self.next_register();

        let stmt = match intrinsic {
            Intrinsic::DynamicContains => AleoStmt::ContainsDynamic(prog, net, mapping, key, dest.clone()),
            Intrinsic::DynamicGet => {
                let ty = self.visit_type(&input.type_parameters[0].0);
                AleoStmt::GetDynamic(prog, net, mapping, key, dest.clone(), ty)
            }
            Intrinsic::DynamicGetOrUse => {
                let default = args_iter.next().unwrap();
                let ty = self.visit_type(&input.type_parameters[0].0);
                AleoStmt::GetOrUseDynamic(prog, net, mapping, key, default, dest.clone(), ty)
            }
            _ => unreachable!(),
        };

        out.push(stmt);

        Some(AleoExpr::Reg(dest))
    }

    fn visit_tuple_into(&mut self, input: &TupleExpression, out: &mut Vec<AleoStmt>) -> AleoExpr {
        let mut tuple_elements = Vec::with_capacity(input.elements.len());
        for element in &input.elements {
            if let Some(element) = self.visit_expression_into(element, out) {
                tuple_elements.push(element);
            }
        }

        // CAUTION: does not return the destination_register.
        AleoExpr::Tuple(tuple_elements)
    }

    fn generate_intrinsic_into(
        &mut self,
        intrinsic: Intrinsic,
        arguments: &[(AleoExpr, NodeID)],
        out: &mut Vec<AleoStmt>,
    ) -> Option<AleoExpr> {
        let args = arguments.iter().map(|(arg, _)| arg).collect_vec();

        // A helper function to help with `std::prog::checksum`, `std::prog::edition`, and `std::prog::program_owner`.
        let generate_program_core = |program: &str, name: &str| {
            // Get the program ID from the first argument.
            let program_id = ProgramId::from_str_with_network(&program.replace("\"", ""), self.state.network)
                .expect("Type checking guarantees that the program name is valid");
            // If the program name matches the current program ID, then use the operand directly, otherwise fully qualify the operand.
            match program_id.to_string()
                == self.program_id.expect("The program ID is set before traversing the program").to_string()
            {
                true => name.to_string(),
                false => format!("{program_id}/{name}"),
            }
        };

        // Construct and push the instruction directly into `out`.
        match intrinsic {
            Intrinsic::SelfId | Intrinsic::SelfAddress => Some(AleoExpr::RawName(
                self.program_id.expect("The program ID is set before traversing the program").to_string(),
            )),
            Intrinsic::SelfChecksum => Some(AleoExpr::Checksum("checksum".into())),
            Intrinsic::SelfEdition => Some(AleoExpr::RawName("edition".into())),
            Intrinsic::SelfProgramOwner => Some(AleoExpr::RawName("program_owner".into())),
            Intrinsic::SelfCaller => Some(AleoExpr::RawName("self.caller".into())),
            Intrinsic::SelfSigner => Some(AleoExpr::RawName("self.signer".into())),
            Intrinsic::BlockHeight => Some(AleoExpr::RawName("block.height".into())),
            Intrinsic::BlockTimestamp => Some(AleoExpr::RawName("block.timestamp".into())),
            Intrinsic::NetworkId => Some(AleoExpr::RawName("network.id".into())),
            Intrinsic::Commit(variant, ref type_) => {
                let type_ = AleoType::from(*type_);
                let dest_reg = self.next_register();
                out.push(AleoStmt::Commit(variant, args[0].clone(), args[1].clone(), dest_reg.clone(), type_));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::Hash(variant, ref type_) => {
                let dest_reg = self.next_register();
                let type_ = match self.state.network {
                    NetworkName::TestnetV0 => {
                        AleoType::from(type_.to_snarkvm::<TestnetV0>().expect("TYC guarantees that the type is valid"))
                    }
                    NetworkName::MainnetV0 => {
                        AleoType::from(type_.to_snarkvm::<MainnetV0>().expect("TYC guarantees that the type is valid"))
                    }
                };
                out.push(AleoStmt::Hash(variant, args[0].clone(), dest_reg.clone(), type_));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::MappingGet => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::Get(args[0].clone(), args[1].clone(), dest_reg.clone()));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::MappingGetOrUse => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::GetOrUse(args[0].clone(), args[1].clone(), args[2].clone(), dest_reg.clone()));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::MappingSet => {
                out.push(AleoStmt::Set(args[2].clone(), args[0].clone(), args[1].clone()));
                None
            }
            Intrinsic::MappingRemove => {
                out.push(AleoStmt::Remove(args[0].clone(), args[1].clone()));
                None
            }
            Intrinsic::MappingContains => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::Contains(args[0].clone(), args[1].clone(), dest_reg.clone()));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::GroupToXCoordinate => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::Cast(args[0].clone(), dest_reg.clone(), AleoType::GroupX));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::GroupToYCoordinate => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::Cast(args[0].clone(), dest_reg.clone(), AleoType::GroupY));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::GroupGen => Some(AleoExpr::RawName("group::GEN".into())),
            Intrinsic::AleoGenerator => Some(AleoExpr::Generator),
            Intrinsic::AleoGeneratorPowers => Some(AleoExpr::GeneratorPowers),
            Intrinsic::ChaChaRand(type_) => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::RandChacha(dest_reg.clone(), type_.into()));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::SignatureVerify => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::SignVerify(args[0].clone(), args[1].clone(), args[2].clone(), dest_reg.clone()));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::ECDSAVerify(variant) => {
                let dest_reg = self.next_register();
                out.push(AleoStmt::EcdsaVerify(
                    variant,
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    dest_reg.clone(),
                ));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::SnarkVerify => {
                debug_assert_eq!(args.len(), 4, "type checker guarantees SnarkVerify has exactly 4 arguments");
                let dest_reg = self.next_register();
                out.push(AleoStmt::SnarkVerify(
                    SnarkVerifyVariant::Varuna,
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    args[3].clone(),
                    dest_reg.clone(),
                ));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::SnarkVerifyBatch => {
                debug_assert_eq!(args.len(), 4, "type checker guarantees SnarkVerifyBatch has exactly 4 arguments");
                let dest_reg = self.next_register();
                out.push(AleoStmt::SnarkVerify(
                    SnarkVerifyVariant::VarunaBatch,
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    args[3].clone(),
                    dest_reg.clone(),
                ));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::FinalRun => {
                out.push(AleoStmt::Await(args[0].clone()));
                None
            }
            Intrinsic::ProgramChecksum => {
                Some(AleoExpr::Checksum(generate_program_core(&args[0].to_string(), "checksum")))
            }
            Intrinsic::ProgramEdition => {
                Some(AleoExpr::RawName(generate_program_core(&args[0].to_string(), "edition")))
            }
            Intrinsic::ProgramOwner => {
                Some(AleoExpr::RawName(generate_program_core(&args[0].to_string(), "program_owner")))
            }
            Intrinsic::FunctionChecksum => {
                // `args[1]` is an identifier literal, rendered as `'foo'`; strip the quotes to recover
                // the bare component name. The operand is `<component>/checksum`, fully qualified with the
                // program ID when it differs from the current program.
                let component = args[1].to_string();
                let component = component.trim_matches('\'');
                let name = format!("{component}/checksum");
                Some(AleoExpr::Checksum(generate_program_core(&args[0].to_string(), &name)))
            }
            Intrinsic::Serialize(variant) => {
                // Get the input type.
                let Some(input_type) = self.state.type_table.get(&arguments[0].1).map(|t| self.state.types.resolve(t))
                else {
                    panic!("All types should be known at this phase of compilation");
                };
                // Get the instruction variant.
                let is_raw = matches!(variant, SerializeVariant::ToBitsRaw);
                // Get the size in bits of the input type.
                fn struct_not_supported<T, U>(_: &T) -> anyhow::Result<U> {
                    bail!("structs are not supported")
                }
                let size_in_bits = match self.state.network {
                    NetworkName::TestnetV0 => {
                        input_type.size_in_bits::<TestnetV0, _, _>(is_raw, &struct_not_supported, &struct_not_supported)
                    }
                    NetworkName::MainnetV0 => {
                        input_type.size_in_bits::<MainnetV0, _, _>(is_raw, &struct_not_supported, &struct_not_supported)
                    }
                }
                .expect("TYC guarantees that all types have a valid size in bits");

                let dest_reg = self.next_register();
                let output_type = AleoType::Array { inner: Box::new(AleoType::Boolean), len: size_in_bits as u32 };
                let input_type = self.visit_type(&input_type);
                out.push(AleoStmt::Serialize(variant, args[0].clone(), input_type, dest_reg.clone(), output_type));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::Deserialize(variant, output_type) => {
                // Get the input type.
                let Some(input_type) = self.state.type_table.get(&arguments[0].1).map(|t| self.state.types.resolve(t))
                else {
                    panic!("All types should be known at this phase of compilation");
                };

                let dest_reg = self.next_register();
                let input_type = self.visit_type(&input_type);
                let output_type = self.visit_type(&output_type);
                out.push(AleoStmt::Deserialize(variant, args[0].clone(), input_type, dest_reg.clone(), output_type));
                Some(AleoExpr::Reg(dest_reg))
            }
            Intrinsic::OptionalUnwrap | Intrinsic::OptionalUnwrapOr => {
                panic!("`Optional` intrinsics should have been lowered before code generation")
            }
            Intrinsic::VectorPush
            | Intrinsic::VectorPop
            | Intrinsic::VectorGet
            | Intrinsic::VectorSet
            | Intrinsic::VectorLen
            | Intrinsic::VectorClear
            | Intrinsic::VectorSwapRemove => {
                panic!("`Vector` intrinsics should have been lowered before code generation")
            }
            // Dynamic dispatch intrinsics are handled in visit_intrinsic_into.
            Intrinsic::DynamicCall
            | Intrinsic::DynamicContains
            | Intrinsic::DynamicGet
            | Intrinsic::DynamicGetOrUse => {
                unreachable!("Dynamic dispatch intrinsics are handled in visit_intrinsic_into")
            }
        }
    }

    #[allow(dead_code)]
    pub fn clone_register(&mut self, register: &AleoExpr, typ: &TypeKind) -> (AleoExpr, Vec<AleoStmt>) {
        let mut stmts = Vec::new();
        let expr = self.clone_register_into(register, typ, &mut stmts);
        (expr, stmts)
    }

    pub(super) fn clone_register_into(
        &mut self,
        register: &AleoExpr,
        typ: &TypeKind,
        out: &mut Vec<AleoStmt>,
    ) -> AleoExpr {
        let new_reg = self.next_register();
        match typ {
            TypeKind::Address => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Address));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Boolean => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Boolean));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Field => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Field));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Group => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Group));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Scalar => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Scalar));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Signature => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Signature));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::DynRecord => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::DynamicRecord));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Identifier => {
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), AleoType::Identifier));
                AleoExpr::Reg(new_reg)
            }
            TypeKind::Integer(int) => {
                let aleo_ty = match int {
                    IntegerType::U8 => AleoType::U8,
                    IntegerType::U16 => AleoType::U16,
                    IntegerType::U32 => AleoType::U32,
                    IntegerType::U64 => AleoType::U64,
                    IntegerType::U128 => AleoType::U128,
                    IntegerType::I8 => AleoType::I8,
                    IntegerType::I16 => AleoType::I16,
                    IntegerType::I32 => AleoType::I32,
                    IntegerType::I64 => AleoType::I64,
                    IntegerType::I128 => AleoType::I128,
                };
                out.push(AleoStmt::Cast(register.clone(), new_reg.clone(), aleo_ty));
                AleoExpr::Reg(new_reg)
            }

            TypeKind::Array(array_type) => {
                // We need to cast the old array's members into the new array.
                let len = array_type.length.as_u32().expect("length should be known at this point");
                let elems = (0..len)
                    .map(|i| AleoExpr::ArrayAccess(Box::new(register.clone()), Box::new(AleoExpr::U32(i))))
                    .collect::<Vec<_>>();

                out.push(AleoStmt::Cast(AleoExpr::Tuple(elems), new_reg.clone(), self.visit_type(typ)));
                AleoExpr::Reg(new_reg)
            }

            TypeKind::Composite(comp_ty) => {
                let current_program = self.program_id.unwrap().as_symbol();
                // We need to cast the old struct or record's members into the new one.
                let composite_location = comp_ty.path.expect_global_location();
                let comp = self
                    .state
                    .symbol_table
                    .lookup_record(current_program, composite_location)
                    .or_else(|| self.state.symbol_table.lookup_struct(current_program, composite_location))
                    .unwrap();
                // Records are emitted with `owner` as the first field regardless of source
                // order (see `visit_record` in `program.rs`), so reorder here too to keep
                // the cast operand list aligned with the declared record schema.
                // Match `program.rs` in dropping empty-typed members (`Unit`, zero-length arrays)
                // so the cast operand list lines up with the declared schema.
                let is_record = comp.is_record;
                let owner = is_record.then(|| comp.members.iter().find(|m| m.identifier.name == sym::owner)).flatten();
                let elems = owner
                    .into_iter()
                    .chain(comp.members.iter().filter(|m| !is_record || m.identifier.name != sym::owner))
                    .filter(|member| !member.type_.kind().is_empty())
                    .map(|member| {
                        AleoExpr::MemberAccess(Box::new(register.clone()), member.identifier.name.to_string())
                    })
                    .collect();
                out.push(AleoStmt::Cast(
                    AleoExpr::Tuple(elems),
                    new_reg.clone(),
                    self.visit_type_with_visibility(typ, None).0,
                ));
                AleoExpr::Reg(new_reg)
            }

            TypeKind::Optional(_) => panic!("All optional types should have been lowered by now."),

            TypeKind::Vector(_) => panic!("All vector types should have been lowered by now."),

            TypeKind::Mapping(..)
            | TypeKind::Future(..)
            | TypeKind::Tuple(..)
            | TypeKind::Ident(..)
            | TypeKind::String
            | TypeKind::Unit
            | TypeKind::Numeric
            | TypeKind::Err => panic!("Objects of type {typ} cannot be cloned."),
        }
    }
}
