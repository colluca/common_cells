# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Report where and why a translation stops.

[`TranslationError`][sv2lean.diagnostics.TranslationError] is the error that stops a
translation, at a [`Loc`][sv2lean.diagnostics.Loc] in the sources.
[`unsupported`][sv2lean.diagnostics.unsupported] and [`invalid`][sv2lean.diagnostics.invalid]
create the errors of the two most common kinds.
"""

import dataclasses


@dataclasses.dataclass(frozen=True)
class Loc:
    """A position in a SystemVerilog source file.

    `file` is the path of the file, and `line` and `col` are the line and column numbers,
    counted from 1. A position inside a macro expansion refers to where the expanded text was
    written, not to where the macro is used.
    """
    file: str
    line: int
    col: int

    def __str__(self):
        """Format the location as `file:line:col`."""
        return '{}:{}:{}'.format(self.file, self.line, self.col)


# The kinds of error.
UNSUPPORTED = 'unsupported'  # valid SV that is outside the subset sv2lean translates
INVALID = 'invalid'          # input that is not valid SV, or cannot be translated as written
INPUT = 'input'              # inputs that cannot be read or used, e.g. an unknown top module


class TranslationError(Exception):
    """An error that stops a translation.

    A translation fails closed. A construct outside the supported subset, a name that does not
    resolve, or any other input that sv2lean cannot translate faithfully raises this error at
    its source location, instead of being skipped or reported as a warning. The error stops the
    whole translation, and `sv2lean translate` then writes it to `diagnostics.json` and
    nothing else (see [`cli`][sv2lean.cli]).
    """

    def __init__(self, loc, message, kind=UNSUPPORTED):
        """Create an error of the given kind, with a message for the user.

        `loc` is the [`Loc`][sv2lean.diagnostics.Loc] of the construct that stopped the
        translation, or None if the error concerns the input as a whole, such as a file that
        cannot be read. `kind` is `UNSUPPORTED`, `INVALID` or `INPUT`.
        """
        super().__init__(message)
        self.loc = loc
        self.message = message
        self.kind = kind

    def __str__(self):
        """Format the error for the terminal, e.g. `a.sv:3:5: unsupported: ...`."""
        where = '{}: '.format(self.loc) if self.loc else ''
        return '{}{}: {}'.format(where, self.kind, self.message)

    def to_dict(self):
        """Convert the error to the JSON form written to `diagnostics.json`."""
        return {'location': str(self.loc) if self.loc else None, 'kind': self.kind,
                'message': self.message}


def unsupported(loc, message):
    """Return an error, at `loc`, for valid SystemVerilog that sv2lean does not translate."""
    return TranslationError(loc, message, UNSUPPORTED)


def invalid(loc, message):
    """Return an error, at `loc`, for input that is not valid SystemVerilog or that cannot be
    translated as written, such as a signal with two drivers.
    """
    return TranslationError(loc, message, INVALID)
