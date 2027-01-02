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

use crate::{CompilerState, expression_can_be_discarded};

use leo_ast::Expression;
use leo_span::Symbol;

pub struct DeadCodeEliminatingVisitor<'a> {
    pub state: &'a mut CompilerState,

    /// Dense bitset of used variables in the current function body, indexed directly by
    /// `Symbol::as_u32()`.
    ///
    /// At this stage of compilation SSA guarantees every defined local has a unique `Symbol`,
    /// and `Symbol` IDs are small dense integers, so 1 bit per symbol fits comfortably in L1d
    /// cache (~5 KiB for 40,960 symbols) with O(1) zero-hash lookups and zero collisions.
    pub used_bits: Vec<u64>,

    /// The name of the program currently being processed.
    pub unit_name: Symbol,
}

impl DeadCodeEliminatingVisitor<'_> {
    /// Clears the used-variable bitset while retaining its allocated backing storage.
    #[inline]
    pub(crate) fn clear_used(&mut self) {
        self.used_bits.fill(0);
    }

    /// Marks `symbol` as live in O(1) without hashing.
    #[inline]
    pub(crate) fn mark_used(&mut self, symbol: Symbol) {
        let idx = symbol.as_u32() as usize;
        let word = idx >> 6;
        if word >= self.used_bits.len() {
            self.used_bits.resize((word + 1).next_power_of_two().max(256), 0);
        }
        self.used_bits[word] |= 1u64 << (idx & 63);
    }

    /// Returns `true` if `symbol` has been marked live in O(1) without hashing.
    #[inline]
    pub(crate) fn is_used(&self, symbol: Symbol) -> bool {
        let idx = symbol.as_u32() as usize;
        let word = idx >> 6;
        word < self.used_bits.len() && (self.used_bits[word] & (1u64 << (idx & 63))) != 0
    }

    pub fn can_discard(&self, expr: &Expression) -> bool {
        expression_can_be_discarded(expr, self.state)
    }
}
