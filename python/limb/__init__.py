"""Python interface and independent reference oracle for `limb`."""

from . import oracle

try:
    from . import _native as native
except ImportError:  # pragma: no cover - pure-Python mode before building limb-py
    native = None

__all__ = ["native", "oracle"]
