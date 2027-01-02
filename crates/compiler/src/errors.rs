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

use leo_errors::{Backtraced, Formatted};
use leo_span::Span;

use std::{
    error::Error as ErrorArg,
    fmt::{Debug, Display},
};

const CODE_PREFIX: &str = "CMP";
const CODE_MASK: i32 = 6000;

pub(crate) fn file_read_error(path: impl Debug, error: impl ErrorArg) -> Backtraced {
    Backtraced::error(CODE_PREFIX, CODE_MASK, format!("cannot read file `{path:?}`: {error}"))
        .with_help("Verify that the file exists and that the current process has permission to read it.")
}

pub(crate) fn program_name_should_match_file_name(
    program_name: impl Display,
    file_name: impl Display,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 4,
        format!("the program name `{program_name}` must match the file name {file_name}"),
        span,
    )
    .with_help(format!("Rename the program to match {file_name}, or rename the file to match `{program_name}`."))
}

pub(crate) fn imported_program_not_found(
    main_program_name: impl Display,
    dependency_name: impl Display,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 6,
        format!(
            "`{main_program_name}` imports `{dependency_name}`, but `{dependency_name}` is not declared in the program manifest"
        ),
        span,
    )
    .with_help(format!("Add `{dependency_name}` as a dependency in `program.json`. Run `leo add --help` for details."))
}

// Duplicated from package — same message, different code.
pub(crate) fn failed_path(path: impl Display, err: impl Display) -> Backtraced {
    Backtraced::error(CODE_PREFIX, CODE_MASK + 16, format!("cannot find path `{path}`: {err}"))
        .with_help("Verify the path exists and is accessible from the current working directory.")
}

pub(crate) fn finalize_exceeds_max_positions(
    program: impl Display,
    function: impl Display,
    count: usize,
    max_positions: usize,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 20,
        format!(
            "`finalize` block for `{program}/{function}` exceeds the Aleo bytecode limit of {max_positions} positions (found {count})"
        ),
        span,
    )
    .with_help("Reduce the number of branches, loops, or statements in the `final` block.")
}

pub(crate) fn finalize_exceeds_max_calls(
    program: impl Display,
    function: impl Display,
    count: usize,
    max_calls: usize,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 21,
        format!(
            "`finalize` block for `{program}/{function}` exceeds the Aleo bytecode limit of {max_calls} calls (found {count})"
        ),
        span,
    )
    .with_help("Reduce the number of `view` or dynamic calls inside the `final` block.")
}

pub(crate) fn block_exceeds_max_positions(
    program: impl Display,
    function: impl Display,
    count: usize,
    max_positions: usize,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 22,
        format!(
            "`view` function `{program}/{function}` exceeds the Aleo bytecode limit of {max_positions} positions (found {count})"
        ),
        span,
    )
    .with_help("Reduce the number of branches, loops, or statements in the `view` function.")
}

pub(crate) fn constructor_exceeds_max_positions(
    program: impl Display,
    count: usize,
    max_positions: usize,
    span: Span,
) -> Formatted {
    Formatted::error(
        CODE_PREFIX,
        CODE_MASK + 23,
        format!(
            "`constructor` for `{program}` exceeds the Aleo bytecode limit of {max_positions} positions (found {count})"
        ),
        span,
    )
    .with_help("Reduce the number of branches, loops, or statements in the `constructor`.")
}
