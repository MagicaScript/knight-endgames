"""Verify the finite-board and infinite-lattice knight results."""

import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"
SOURCE = "https://arxiv.org/src/2612.15793v1"
CERTIFICATES = (
    "K/axis.csv",
    "K/diagonal.csv",
    "NN_axis/fast.csv",
    "NN_diag/cert15b.txt",
)
LEAN = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
RUST = "1.93.0"
MODULES = ("Angel", "Fold", "Mate", "Ranks", "Route", "Wall")


def run(*args: str | Path) -> None:
    subprocess.run(args, check=True, cwd=ROOT)


def available(name: str, prefix: str) -> bool:
    if not shutil.which(name):
        return False
    result = subprocess.run([name, "--version"], capture_output=True, text=True, cwd=ROOT)
    return result.returncode == 0 and result.stdout.startswith(prefix)


def compilers() -> tuple[list[str], list[str]]:
    version = LEAN.split(":v")[1]
    if available("lean", f"Lean (version {version},"):
        lean = ["lean"]
    elif shutil.which("elan"):
        run("elan", "toolchain", "install", LEAN)
        lean = ["elan", "run", LEAN, "lean"]
    else:
        raise SystemExit(f"Install {LEAN} or elan, as described in README.md.")

    if available("rustc", f"rustc {RUST} "):
        rustc = ["rustc"]
    elif shutil.which("rustup"):
        run("rustup", "toolchain", "install", RUST, "--profile", "minimal")
        rustc = ["rustup", "run", RUST, "rustc"]
    else:
        raise SystemExit(f"Install Rust {RUST} or rustup, as described in README.md.")
    return lean, rustc


def certificates() -> Path:
    data = BUILD / "2612.15793v1"
    if not all((data / name).is_file() for name in CERTIFICATES):
        with urlopen(SOURCE, timeout=60) as response:
            raw = response.read()
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as source:
            for name in CERTIFICATES:
                member = source.extractfile(f"anc/{name}")
                if member is None:
                    raise ValueError(f"Missing certificate {name}")
                path = data / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(member.read())
    return data


def main() -> None:
    BUILD.mkdir(exist_ok=True)
    for variable in ("TEMP", "TMP", "TMPDIR"):
        os.environ[variable] = str(BUILD)
    lean, rustc = compilers()
    os.environ["LEAN_PATH"] = str(BUILD)
    for name in (*MODULES, "lattice/LatticeMates", "lattice/Tent"):
        output = ["-o", BUILD / "Angel.olean"] if name == "Angel" else []
        run(*lean, "-DwarningAsError=true", *output, f"{name}.lean")
        print(f"Checked {name}.lean", flush=True)
    binary = BUILD / ("verify_strips.exe" if sys.platform == "win32" else "verify_strips")
    run(*rustc, "--edition=2024", "-O", "-Dwarnings", "verify_strips.rs", "-o", binary)
    run(binary, certificates())
    lower = BUILD / ("shorter.exe" if sys.platform == "win32" else "shorter")
    run(*rustc, "--edition=2024", "-O", "-Dwarnings", "-C", "overflow-checks=yes",
        "lattice/shorter.rs", "-o", lower)
    run(lower)


if __name__ == "__main__":
    main()
