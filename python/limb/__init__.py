"""Python interface, algebraic expression DSL, class index reader, and reference oracle for `limb`."""

from . import classes, expr, oracle
from .classes import ClassIndex
from .expr import ExpressionError, Result, compile_expr, evaluate_expr

try:
    from . import _native as native
except ImportError:  # pragma: no cover - pure-Python mode before building limb-py
    native = None

__all__ = [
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
