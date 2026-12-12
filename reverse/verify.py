#!/usr/bin/env python3
"""Verify the cyclic reverse direction and, with the forward project, both directions."""
from pathlib import Path
import argparse
import difflib
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from port435 import ROOT, generate, read_manifest

LOCAL = ("TileSpectrum", "TileMasks", "CyclicReverse", "AuditReverse")
COMBINED = ("CyclicEquivalence", "AuditEquivalence")
PARTS = ("Rich", "Inner", "Axis", "Balance", "Split", "Both", "Each",
         "Bridge", "Disjoint", "Counts", "Low", "General", "Heavy", "Short", "Complete")


def check_files():
    for line in (ROOT / "checksums.sha256").read_text().splitlines():
        digest, filename = line.split("  ", 1)
        if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit("Snapshot hash mismatch: " + filename)


def check_audit(module, output):
    expected = (ROOT / (module + ".txt")).read_text(encoding="utf-8")
    if expected != output:
        delta = difflib.unified_diff(expected.splitlines(True), output.splitlines(True),
                                     "expected", "observed")
        raise SystemExit("".join(delta))
    print(output, end="", flush=True)


def build(opt, work):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    src = work / "adapted"
    out = work / "compiled"
    out.mkdir()
    logs = work / "logs"
    logs.mkdir()
    modules = generate(opt.source, src)
    if opt.forward_build:
        p = opt.forward_build.resolve()
        if not opt.reverse_only and not (p / "Fuglede/Case210Complete.olean").is_file():
            raise SystemExit("Missing Fuglede/Case210Complete.olean in --forward-build")
        search = [str(p)]
    else:
        search = []
    search.extend(str(Path(item).resolve()) for item in env.get("LEAN_PATH", "").split(os.pathsep) if item)
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + search)
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Lean is not on PATH")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    print(version, flush=True)
    if ("version " + read_manifest()["target_lean"] + ",") not in version:
        raise SystemExit("This port targets Lean 4.35.0.")

    def compile_module(base, name):
        print("Checking " + name, flush=True)
        rel = Path(*name.split("."))
        dest = out / rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run([lean, "-j1", "-R", str(base), str(base / rel.with_suffix(".lean")),
                               "-o", str(dest)], env=env, cwd=work,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        text = proc.stdout
        (logs / (name + ".txt")).write_text(text, encoding="utf-8")
        if proc.returncode or not dest.exists() or any(t in text for t in
                ("sorryAx", "Lean.ofReduceBool", "native_decide", "error:", "declaration uses `sorry`")):
            print(text, file=sys.stderr)
            raise SystemExit("Verification failed in " + name)
        if name in ("AuditReverse", "AuditEquivalence"):
            check_audit(name, text)

    for filename in modules:
        compile_module(src, Path(filename).stem)
    for name in LOCAL:
        compile_module(ROOT, name)
    if opt.reverse_only:
        return
    if opt.structural:
        # Local test mode. Stage the separately frozen forward source under the package module paths.
        fwd = work / "forward"
        (fwd / "Fuglede").mkdir(parents=True)
        # Lean resolves a module root at the first matching package directory.
        for path in search:
            ref = Path(path) / "Fuglede"
            if (ref / "MultiResidual.olean").is_file():
                (out / "Fuglede").mkdir(exist_ok=True)
                for artefact in ref.iterdir():
                    if not artefact.name.startswith("Case210"):
                        (out / "Fuglede" / artefact.name).symlink_to(artefact.resolve())
                break
        else:
            raise SystemExit("Missing Fuglede.MultiResidual on LEAN_PATH")
        for suffix in PARTS:
            name = "Case210" + suffix
            text = (opt.structural / (name + ".lean")).read_text(encoding="utf-8")
            text = text.replace("import Case210", "import Fuglede.Case210")
            (fwd / "Fuglede" / (name + ".lean")).write_text(text, encoding="utf-8")
            compile_module(fwd, "Fuglede." + name)
    for name in COMBINED:
        compile_module(ROOT, name)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, required=True, help="Local original repository or its formal directory.")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--structural", type=Path, help="Use the independent structural snapshot for standalone testing.")
    mode.add_argument("--forward-build", type=Path, help="Forward build root containing Fuglede/Case210Complete.olean.")
    ap.add_argument("--reverse-only", action="store_true", help="Do not load Fuglede.Case210Complete.")
    ap.add_argument("--keep", type=Path, help="Keep this run in a new directory instead of a temporary one.")
    opt = ap.parse_args()
    check_files()
    if opt.keep:
        opt.keep.mkdir(parents=True, exist_ok=False)
        build(opt, opt.keep.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="cyclic-reverse-") as work:
            build(opt, Path(work).resolve())
    check_files()
    print("Verified the selected entry points and their audited axiom lists.", flush=True)


if __name__ == "__main__":
    main()
