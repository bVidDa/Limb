"""Python interface, algebraic expression DSL, class index reader, and reference oracle for `limb`."""

from . import classes, expr, oracle
from .classes import ClassIndex
from .expr import ExpressionError, Result, compile_expr, evaluate_expr

__version__ = "1.2.1-rc2"

try:
    from . import _native as native
except ImportError:  # pragma: no cover - pure-Python mode before building limb-py
    native = None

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
    for _name in sorted(dir(native)):
        if not _name.startswith("_") and _name not in globals():
            globals()[_name] = getattr(native, _name)
            __all__.append(_name)
