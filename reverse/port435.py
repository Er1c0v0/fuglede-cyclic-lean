#!/usr/bin/env python3
"""Reproduce or verify the local 4.35 adaptation of Prajapati's cyclic T2 sources.

Input is a read-only 'formal' directory from
https://github.com/infinityscroll/coven-meyerowitz-t2/tree/46d697305f341e62fa11aa3f5deee20bbf3e4914/formal .
The script contains only the changes and does not download dependencies.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def replace_section(text, start, end, replacement):
    a = text.index(start)
    b = text.index(end, a)
    return text[:a] + replacement + text[b:]


def port(name, text):
    s = text.replace("import Mathlib.Data.Complex.Basic",
                     "import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar")
    s = s.replace("import Mathlib.Analysis.Fourier.ZMod",
                  "import FugledeCyclic.Defs\nimport FugledeCyclic.Pairing")
    s = s.replace("Finsupp.equivFunOnFinite.symm (fun",
                  "AddMonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm (fun")
    s = s.replace("f.sum (fun", "f.coeff.sum (fun").replace("f.support", "f.coeff.support")
    names = [
        ("mapRangeRingHom_apply", "coeff_mapRingHom"),
        ("mapRangeRingHom", "mapRingHom"),
        ("single_mul_apply", "coeff_single_mul_apply"),
        ("single_apply", "coeff_single, Finsupp.single_apply"),
        ("mul_apply_left", "coeff_mul_apply_left"),
    ]
    for old, new in names:
        s = s.replace("AddMonoidAlgebra." + old, "AddMonoidAlgebra." + new)
    if name == "StripeCollapse":
        s = s.replace("namespace StripeCollapse", """namespace CMPort
scoped instance {G R : Type*} [Semiring R] :
    CoeFun (AddMonoidAlgebra R G) (fun _ => G → R) := ⟨fun f => f.coeff⟩
end CMPort
open scoped CMPort

namespace StripeCollapse""", 1)
        s = s.replace("Finsupp.mapDomain (fun", "AddMonoidAlgebra.mapDomain (fun")
        s = s.replace("Finsupp.single", "AddMonoidAlgebra.single")
        s = s.replace("rw [Finsupp.sum_single]",
                      "exact congrArg (fun a : AddMonoidAlgebra (ZMod p) G => a ^ p) "
                      "(AddMonoidAlgebra.sum_coeff_single f).symm")
        s = s.replace("    _ = AddMonoidAlgebra.mapDomain (fun g : G => p • g) f := rfl",
                      """    _ = AddMonoidAlgebra.mapDomain (fun g : G => p • g) f := by
      conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f, AddMonoidAlgebra.mapDomain_sum]
      simp only [AddMonoidAlgebra.mapDomain_single]""")
        s = s.replace("    dsimp only at heval\n", "")
        s = s.replace("rw [Finsupp.mapDomain_apply",
                      "rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective")
        s = s.replace("simp only [Finsupp.zero_apply]",
                      "simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]")
    elif "AddMonoidAlgebra" in s:
        lines = s.splitlines()
        n = max(i for i, line in enumerate(lines) if line.startswith("import "))
        extra = "" if "import StripeCollapse" in s else "import StripeCollapse\n"
        lines.insert(n + 1, extra + "open scoped CMPort")
        s = "\n".join(lines) + "\n"
    if name == "PeriodicDescent":
        s = s.replace("[Finsupp.smul_apply, nsmul_eq_mul] using\n",
                      "[Finsupp.smul_apply, nsmul_eq_mul] using!\n")
    if name == "CommonComplementLift":
        s = s.replace("Finsupp.coe_zero, Pi.zero_apply",
                      "AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply")
    if name == "FourierPeriod":
        s = s.replace("The proof uses Mathlib's proved discrete Fourier inversion equivalence;",
                      "For Lean 4.35 inversion is derived here from FugledeCyclic.charPair_sum;")
        s = replace_section(s, "/-- Mathlib", "theorem dft_zero",
                            (ROOT / "Fourier435.inc").read_text(encoding="utf-8"))
        s = s.replace("ZMod.dft f k", "dft f k")
        s = replace_section(s, "  have hinv (y", "  rw [hinv", "  have hinv := inversion f\n")
    if name == "SpectralIdentities":
        s = s.replace("(ZMod.dft (N := N) (E := ℂ)).injective", "FourierPeriod.dft_injective")
        s = s.replace("ZMod.dft", "FourierPeriod.dft")
        s = s.replace("Mathlib's proved DFT equivalence", "the locally proved finite Fourier inversion")
    if name == "ActualIntegerReduction":
        s = s.replace("    dsimp only at hc\n", "")
    return s


def read_manifest():
    manifest = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))
    entries = manifest["modules"]
    if len(entries) != 30 or len({e["path"] for e in entries}) != 30:
        raise ValueError("Wrong module list")
    for e in entries:
        path = Path(e["path"])
        if path.parent != Path("formal") or path.suffix != ".lean" or not path.stem.isidentifier():
            raise ValueError("Expected a single Lean module below formal/")
    return manifest


def checked_sources(source):
    """Validate every original and every adaptation before writing the first output."""
    manifest = read_manifest()
    if (source / "formal").is_dir():
        source = source / "formal"
    result = {}
    for entry in manifest["modules"]:
        filename = Path(entry["path"]).name
        raw = (source / filename).read_bytes()
        git_id = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if git_id != entry["git_blob"] or hashlib.sha256(raw).hexdigest() != entry["source_sha256"]:
            raise ValueError("Source does not match the pinned Git commit: " + filename)
        cooked = port(Path(filename).stem, raw.decode("utf-8")).encode("utf-8")
        if hashlib.sha256(cooked).hexdigest() != entry["adapted_sha256"]:
            raise ValueError("Unexpected adapted file digest for " + filename)
        result[filename] = cooked
    return result


def generate(source, output, verify=False):
    data = checked_sources(source)
    if not verify:
        output.mkdir(parents=True, exist_ok=True)
    for name, cooked in data.items():
        dest = output / name
        if dest.exists() or verify:
            if dest.read_bytes() != cooked:
                raise ValueError("Different output exists: " + str(dest))
        else:
            with dest.open("xb") as handle:
                handle.write(cooked)
    print("Verified 30 Git blob IDs, 30 input SHA-256 and 30 output SHA-256 values.", flush=True)
    return list(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True,
                        help="Local checkout, or the directory containing formal/*.lean directly.")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--verify", action="store_true", help="Compare without writing any files.")
    opt = parser.parse_args()
    if not opt.verify and opt.output.resolve() in (
        opt.source.resolve(), (opt.source / "formal").resolve()
    ):
        raise SystemExit("Choose an output directory separate from the source.")
    generate(opt.source, opt.output, opt.verify)


if __name__ == "__main__":
    main()
