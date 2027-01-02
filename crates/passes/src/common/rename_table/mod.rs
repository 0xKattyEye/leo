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

use leo_ast::NodeID;
use leo_span::Symbol;

use fxhash::FxHashMap;

/// Snapshot of bindings modified within a single lexical scope (e.g. a conditional branch),
/// preserving first-write order for deterministic phi emission.
#[derive(Debug, Default)]
pub(crate) struct ScopeSnapshot {
    /// Unique symbols written in this scope, in first-appearance order, paired with their
    /// final `(renamed_symbol, node_id)` at scope exit.
    pub(crate) entries: Vec<(Symbol, Symbol, NodeID)>,
    /// O(1) lookup index populated only when a branch writes more than 16 distinct variables.
    index: Option<FxHashMap<Symbol, (Symbol, NodeID)>>,
}

impl ScopeSnapshot {
    fn new(entries: Vec<(Symbol, Symbol, NodeID)>) -> Self {
        let index = if entries.len() > 16 {
            Some(entries.iter().map(|&(orig, name, id)| (orig, (name, id))).collect())
        } else {
            None
        };
        Self { entries, index }
    }

    #[inline]
    pub(crate) fn get(&self, symbol: Symbol) -> Option<(Symbol, NodeID)> {
        if let Some(index) = &self.index {
            index.get(&symbol).copied()
        } else {
            self.entries.iter().find(|&&(orig, _, _)| orig == symbol).map(|&(_, name, id)| (name, id))
        }
    }
}

type WriteEntry = (Symbol, Symbol, NodeID);
type ScopeFrame = (usize, Vec<WriteEntry>);

/// Flat undo-log scoped rename table for SSA construction.
///
/// Stores the active `(renamed_symbol, node_id)` for every live variable in a single flat
/// `FxHashMap` (giving O(1) lookup independent of block nesting depth) and tracks per-scope
/// mutations on an undo stack so entering/exiting blocks reuses buffers without heap allocation.
#[derive(Debug, Default)]
pub struct RenameTable {
    /// Active mapping from original symbol -> `(current_renamed_symbol, node_id)`.
    current: FxHashMap<Symbol, (Symbol, NodeID)>,
    /// Undo log restoring `current` when exiting scopes: `(original_symbol, previous_value)`.
    undo: Vec<(Symbol, Option<(Symbol, NodeID)>)>,
    /// Stack of active scopes: `(undo_mark, [(original_symbol, latest_renamed_symbol, node_id)])`.
    scopes: Vec<ScopeFrame>,
    /// Recycled write-list buffers from popped scopes to avoid per-block allocations.
    buffer_pool: Vec<Vec<(Symbol, Symbol, NodeID)>>,
    /// Scratch index (`symbol -> position in entries`) for O(K) deduplication when a branch
    /// writes many variables, preserving first-appearance order while keeping the final write.
    seen_scratch: FxHashMap<Symbol, usize>,
}

impl RenameTable {
    /// Creates an empty `RenameTable`.
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Clears all active bindings and scopes while retaining allocated map/vec capacity.
    pub(crate) fn reset(&mut self) {
        self.current.clear();
        self.undo.clear();
        for (_, buf) in self.scopes.drain(..) {
            self.buffer_pool.push(buf);
        }
    }

    /// Enters a new lexical scope.
    #[inline]
    pub(crate) fn push(&mut self) {
        let buf = self.buffer_pool.pop().unwrap_or_default();
        self.scopes.push((self.undo.len(), buf));
    }

    /// Exits the current lexical scope, unwinding its writes and returning a snapshot of all
    /// variables modified in the scope (in first-appearance order).
    pub(crate) fn pop_snapshot(&mut self) -> ScopeSnapshot {
        let (undo_mark, written) = self.scopes.pop().expect("unmatched RenameTable::pop_snapshot");

        // Deduplicate `written` in O(K) while preserving first-appearance order to match `IndexMap::keys()`.
        let mut entries: Vec<(Symbol, Symbol, NodeID)> = Vec::with_capacity(written.len().min(16));
        if written.len() <= 16 {
            for &(sym, new_sym, id) in &written {
                if let Some(existing) = entries.iter_mut().find(|e| e.0 == sym) {
                    existing.1 = new_sym;
                    existing.2 = id;
                } else {
                    entries.push((sym, new_sym, id));
                }
            }
        } else {
            self.seen_scratch.clear();
            for &(sym, new_sym, id) in &written {
                if let Some(&idx) = self.seen_scratch.get(&sym) {
                    entries[idx].1 = new_sym;
                    entries[idx].2 = id;
                } else {
                    self.seen_scratch.insert(sym, entries.len());
                    entries.push((sym, new_sym, id));
                }
            }
        }
        // Return the scratch buffer to the pool for reuse.
        let mut buf = written;
        buf.clear();
        self.buffer_pool.push(buf);

        // Unwind `current` back to `undo_mark`.
        while self.undo.len() > undo_mark {
            let (sym, prev) = self.undo.pop().unwrap();
            match prev {
                Some(old) => {
                    self.current.insert(sym, old);
                }
                None => {
                    self.current.remove(&sym);
                }
            }
        }

        ScopeSnapshot::new(entries)
    }

    /// Exits the current lexical scope and discards its snapshot.
    #[inline]
    pub(crate) fn pop(&mut self) {
        let (undo_mark, mut buf) = self.scopes.pop().expect("unmatched RenameTable::pop");
        buf.clear();
        self.buffer_pool.push(buf);
        while self.undo.len() > undo_mark {
            let (sym, prev) = self.undo.pop().unwrap();
            match prev {
                Some(old) => {
                    self.current.insert(sym, old);
                }
                None => {
                    self.current.remove(&sym);
                }
            }
        }
    }

    /// Updates the mapping for `symbol` in the current scope.
    #[inline]
    pub(crate) fn update(&mut self, symbol: Symbol, new_symbol: Symbol, id: NodeID) {
        if let Some((_, written)) = self.scopes.last_mut() {
            if let Some(last) = written.last_mut()
                && last.0 == symbol
            {
                last.1 = new_symbol;
                last.2 = id;
            } else {
                written.push((symbol, new_symbol, id));
            }
        }
        match self.current.entry(symbol) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                let prev = *entry.get();
                self.undo.push((symbol, Some(prev)));
                entry.insert((new_symbol, id));
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                self.undo.push((symbol, None));
                entry.insert((new_symbol, id));
            }
        }
    }

    /// Looks up the active renamed symbol for `symbol` in O(1).
    #[inline]
    pub(crate) fn lookup(&self, symbol: Symbol) -> Option<Symbol> {
        self.current.get(&symbol).map(|&(name, _)| name)
    }

    /// Looks up the active `(renamed_symbol, node_id)` for `symbol` in O(1).
    #[inline]
    pub(crate) fn lookup_entry(&self, symbol: Symbol) -> Option<(Symbol, NodeID)> {
        self.current.get(&symbol).copied()
    }

    /// Looks up the node ID for `symbol` in O(1).
    #[inline]
    pub(crate) fn lookup_id(&self, symbol: Symbol) -> Option<NodeID> {
        self.current.get(&symbol).map(|&(_, id)| id)
    }
}

#[cfg(test)]
mod tests {
    use super::RenameTable;
    use leo_span::{Symbol, create_session_if_not_set_then};

    #[test]
    fn small_scope_preserves_first_order_and_final_value() {
        create_session_if_not_set_then(|_| {
            let mut rt = RenameTable::new();
            let a = Symbol::intern("rt_small_a");
            let b = Symbol::intern("rt_small_b");
            let c = Symbol::intern("rt_small_c");
            let a0 = Symbol::intern("rt_small_a0");
            let a1 = Symbol::intern("rt_small_a1");
            let a2 = Symbol::intern("rt_small_a2");
            let b1 = Symbol::intern("rt_small_b1");
            let b2 = Symbol::intern("rt_small_b2");
            let c1 = Symbol::intern("rt_small_c1");

            rt.push();
            rt.update(a, a0, 1);
            rt.push();
            rt.update(a, a1, 2);
            rt.update(b, b1, 3);
            rt.update(a, a2, 4);
            rt.update(c, c1, 5);
            rt.update(b, b2, 6);

            let snap = rt.pop_snapshot();
            let ordered: Vec<Symbol> = snap.entries.iter().map(|&(sym, _, _)| sym).collect();
            assert_eq!(ordered, vec![a, b, c]);
            assert_eq!(snap.get(a), Some((a2, 4)));
            assert_eq!(snap.get(b), Some((b2, 6)));
            assert_eq!(snap.get(c), Some((c1, 5)));
            assert_eq!(rt.lookup(a), Some(a0));
            assert_eq!(rt.lookup(b), None);
        });
    }

    #[test]
    fn large_scope_interleaved_rewrites_keep_first_order_and_final_value() {
        create_session_if_not_set_then(|_| {
            let mut rt = RenameTable::new();
            let target = Symbol::intern("rt_large_target");
            let outer = Symbol::intern("rt_large_outer");
            let target_last = Symbol::intern("rt_large_target_last");

            rt.push();
            rt.update(target, outer, 1);

            rt.push();
            rt.update(target, Symbol::intern("rt_large_v0"), 2);
            for i in 1..20usize {
                let tmp = Symbol::intern(&format!("rt_large_tmp_{i}"));
                rt.update(tmp, tmp, i * 2);
                rt.update(target, Symbol::intern(&format!("rt_large_v{i}")), i * 2 + 1);
            }
            rt.update(target, target_last, 999);

            let snap = rt.pop_snapshot();
            assert!(snap.entries.len() > 16);
            assert_eq!(snap.entries[0].0, target);
            assert_eq!(snap.entries[0].1, target_last);
            assert_eq!(snap.entries[0].2, 999);
            assert_eq!(snap.get(target), Some((target_last, 999)));
            assert_eq!(rt.lookup(target), Some(outer));
            assert_eq!(rt.lookup_id(target), Some(1));
            assert_eq!(rt.lookup(Symbol::intern("rt_large_tmp_1")), None);
        });
    }
}
