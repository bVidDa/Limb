"""Python interface, algebraic expression DSL, and independent reference oracle for `limb`."""

from . import expr, oracle
from .expr import ExpressionError, Result, compile_expr, evaluate_expr

try:
    from . import _native as native
except ImportError:  # pragma: no cover - pure-Python mode before building limb-py
    native = None

__all__ = [
    "ExpressionError",
    "Result",
    "compile_expr",
    "evaluate_expr",
    "expr",
    "native",
    "oracle",
]
