"""Build the native PyO3 extension (`limb._native`) into `python/limb/`."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    manifest = root / "crates" / "limb-py" / "Cargo.toml"
    target_dir = root / "target" / "py"
    env = dict(
        os.environ,
        PYO3_PYTHON=sys.executable,
        CARGO_TARGET_DIR=str(target_dir),
        RUSTC_WRAPPER="",
    )
    subprocess.run(
        ["cargo", "build", "--release", "--manifest-path", str(manifest)],
        cwd=root,
        env=env,
        check=True,
    )
    if sys.platform == "win32":
        src_name, dst_name = "limb_py.dll", "_native.pyd"
    elif sys.platform == "darwin":
        src_name, dst_name = "liblimb_py.dylib", "_native.so"
    else:
        src_name, dst_name = "liblimb_py.so", "_native.so"

    src = target_dir / "release" / src_name
    dst = root / "python" / "limb" / dst_name
    shutil.copyfile(src, dst)
    print(f"Installed native extension: {dst}")


if __name__ == "__main__":
    main()
