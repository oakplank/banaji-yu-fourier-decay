"""Check the frozen scalar proof against Lean and the exact package revisions."""
import argparse
from contextlib import redirect_stdout
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
MODULES = (
    "QuadraticMask", "QuadraticWords", "QuadraticLaw", "BY511FourierTools",
    "BY511Regular", "BY511Model", "BY511Endpoint",
)
ENDPOINT = "CantorTransfers.Quadratic.question511_counterexample"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def run(args, cwd=ROOT, env=None, show=True):
    result = subprocess.run(
        [str(arg) for arg in args], cwd=cwd, env=env, text=True, encoding="utf-8",
        errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if show or result.returncode:
        print(result.stdout.rstrip(), flush=True)
    if result.returncode:
        raise RuntimeError(f"{Path(args[0]).name} returned {result.returncode}")
    return result.stdout


def verify_sources():
    entries = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    files = {}
    for entry in entries:
        digest, name = entry.split("  ", 1)
        path = ROOT / name
        if path.parent != ROOT or name in files:
            raise ValueError(f"Invalid checksum entry: {name}")
        files[name] = digest
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Source digest mismatch: {name}")
    required = {name + ".lean" for name in MODULES} | {
        "lean-toolchain", "lake-manifest.json", "lakefile.toml", "replay.py",
        "check_geometry.py", "quadratic-cosine-controls.py",
    }
    if not required <= files.keys():
        raise ValueError("A required replay input has no checksum")
    print(f"Verified {len(files)} SHA-256 entries. All seven Lean sources are frozen.")


def audit_axioms(output):
    found = set()
    for theorem, listed in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        axioms = set(listed.split(", ")) if listed else set()
        if axioms - AXIOMS:
            raise RuntimeError(f"{theorem} has unexpected axioms: {axioms - AXIOMS}")
        found.add(theorem)
    if "warning:" in output or "sorryAx" in output:
        raise RuntimeError("Lean reported a warning or placeholder")
    return found


def replay(packages):
    verify_sources()
    pins = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    libraries = []
    for pkg in pins:
        path = packages.resolve() / pkg["name"]
        rev = run(["git", "-C", path, "rev-parse", "HEAD"], show=False).strip()
        if rev != pkg["rev"]:
            raise RuntimeError(f"{pkg['name']} is {rev}, expected {pkg['rev']}")
        run(["git", "-C", path, "diff", "--quiet", "HEAD", "--", "*.lean"], show=False)
        print(f"Pinned dependency {pkg['name']} {rev}", flush=True)
        lib = path / ".lake/build/lib/lean"
        if lib.is_dir():
            libraries.append(lib)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    prefix = run(["lean", "+" + toolchain, "--print-prefix"], show=False).strip()
    binary = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    lean = binary / ("lean" + suffix)
    version = run([lean, "--version"])
    if LEAN_COMMIT not in version or "version 4.33.1," not in version:
        raise RuntimeError("Wrong Lean compiler")

    with TemporaryDirectory(prefix="clean-local-oleans-", dir=ROOT) as directory:
        output_dir = Path(directory)
        assert not any(output_dir.iterdir())
        env = os.environ.copy()
        env.pop("LEAN_SYSROOT", None)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [output_dir, *libraries]))
        print("Empty local output. LEAN_PATH contains only that output and pinned package libraries.")
        for module in MODULES:
            print(f"[{timestamp()}] Compiling {module}", flush=True)
            command = [
                lean, "-j2", "--root=" + str(ROOT), "-o", output_dir / (module + ".olean"),
                ROOT / (module + ".lean"),
            ]
            output = run(command, cwd=output_dir, env=env)
            checked = audit_axioms(output)
            if module == MODULES[-1] and ENDPOINT not in checked:
                raise RuntimeError("Missing transitive axiom report for the endpoint")
        print(f"[{timestamp()}] Checking the compiled endpoint with the Lean kernel", flush=True)
        checked = run([binary / ("leanchecker" + suffix), "-v", "BY511Endpoint"],
                      cwd=output_dir, env=env)
        if "replaying BY511Endpoint" not in checked:
            raise RuntimeError("Kernel did not report replaying the endpoint")
    for control in ("check_geometry.py", "quadratic-cosine-controls.py"):
        run([sys.executable, "-X", "utf8", ROOT / control])
    print(f"[{timestamp()}] PASS. Seven modules, endpoint axiom audit, kernel replay and both controls.")


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Existing packages directory with the pinned mathlib cache")
    parser.add_argument("--log", type=Path)
    args = parser.parse_args()
    if args.log:
        with args.log.open("w", encoding="utf-8") as log, redirect_stdout(log):
            replay(args.packages)
    else:
        replay(args.packages)
