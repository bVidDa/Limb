"""Python interface, algebraic expression DSL, class index reader, and reference oracle for `limb`."""

from . import classes, expr, oracle
from .classes import ClassIndex
from .expr import ExpressionError, Result, compile_expr, evaluate_expr

__version__ = "0.5.0"

try:
    from . import _native as native
except ImportError:  # pragma: no cover - pure-Python mode before building limb-py
    native = None

_V05_EXPORTS = (
    "parse_lam",
    "parse_lam_prelude",
    "format_lam",
    "format_db",
    "boxchar",
    "blc_bit_len",
    "ast_nodes",
    "encode_church",
    "decode_church",
    "encode_bool",
    "decode_bool",
    "encode_bin_nat",
    "decode_bin_nat",
    "encode_pair",
    "decode_pair",
    "encode_list",
    "decode_list",
    "ait_census",
    "ait_bb",
    "ait_omega",
    "ait_solomonoff",
    "golf_lam",
    "golf_blc",
    "golf_lid",
    "prove_tree_blc",
    "prove_tree_lam",
    "find_pattern",
    "find_rate",
    "find_unitary",
    "synth_safe",
    "demand_eval",
)

__all__ = [
    "__version__",
    "ClassIndex",
    "ExpressionError",
    "Result",
    "classes",
    "compile_expr",
    "evaluate_expr",
    "expr",
    "native",
    "oracle",
]

if native is not None:
    for _name in _V05_EXPORTS:
        if hasattr(native, _name):
            globals()[_name] = getattr(native, _name)
            __all__.append(_name)
