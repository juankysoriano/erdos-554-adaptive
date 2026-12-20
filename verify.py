"""Audit the Lean proofs after lake build and exercise finite examples.

Use --fresh to replay all local modules in separate kernel environments.
The final asymptotic statement is conditional on Adaptive.Prepared.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = "Records Cover Blocks Packing Ramsey Asymptotic Tables Masked Lift Reading Assembly Result Audit554".split()
NAMES = {
    "Adaptive.Records.obstruction",
    "Adaptive.Records.small_description_family",
    "Adaptive.Tables.avoid",
    "Adaptive.Tables.short_list",
    "Adaptive.Tables.word_bound",
    "Adaptive.Tables.hit_survivors",
    "Adaptive.Masked.heavy",
    "Adaptive.Masked.ordered",
    "Adaptive.cover_of_plans",
    "Adaptive.predictor",
    "Adaptive.Groups.Reads.prefix",
    "Adaptive.Groups.implement",
    "Adaptive.Reading.parallel",
    "Adaptive.record_table",
    "Adaptive.Preparation.assemble",
    "Adaptive.Rule.separates",
    "Adaptive.bridge_exists",
    "Adaptive.prepend",
    "Adaptive.Packing.pack",
    "Adaptive.finite_ramsey",
    "Adaptive.triangle_lower",
    "Adaptive.from_preparations",
}
PROBE = """import Result
open Adaptive
example : (2 + 1)^4 = (81 : ℕ) := by norm_num
example : (4 : ℕ) + 2 * ((1+1)^3-1) < 3 * ((1+1)^3) := by norm_num
example : ¬ Split (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) 0 :=
  fun h => h.1 rfl
example {C : ℝ} (hc : 1 ≤ C) (h : ∀ᶠ s in Filter.atTop, Prepared C s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∃ n : ℕ,
    (c * Real.sqrt k / Real.log k)^k ≤ n ∧ Avoids k n := from_preparations hc h
"""


def require(p, message):
    if not p:
        raise ValueError(message)


def lean(path):
    return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def audit():
    sources = sorted((ROOT / "lean").glob("*.lean"))
    require(sorted(MODULES) == [p.stem for p in sources], "unexpected module list")
    for path in sources:
        require(not re.search(r"\b(sorry|admit|axiom|run_tac|native_decide|unsafe|implemented_by)\b",
                              path.read_text(encoding="utf-8")), f"inspect {path.name}")
    result = lean("lean/Audit554.lean")
    require(result.returncode == 0, result.stdout)
    expected = set()
    for name in NAMES:
        axioms = ("[propext]" if name == "Adaptive.Rule.separates"
                  else "[propext, Classical.choice, Quot.sound]")
        expected.add(f"'{name}' depends on axioms: {axioms}")
    lines = result.stdout.strip().splitlines()
    require(len(lines) == len(expected) and set(lines) == expected, result.stdout)
    print(result.stdout.strip())
    print("PASS ", len(lines), "axiom checks")
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "Probe.lean"
        for label, src in [
            ("conditional theorem and finite margins", PROBE),
            ("wrong leaf count", PROBE.replace("81 :", "80 :")),
            ("insufficient table margin", PROBE.replace("< 3 *", "< 2 *")),
        ]:
            path.write_text(src, encoding="utf-8")
            check = lean(path)
            if src == PROBE:
                require(check.returncode == 0, check.stdout)
                print("PASS  Lean accepted", label)
            else:
                require(check.returncode != 0 and "⊢ False" in check.stdout and
                        check.stdout.count("error:") == 1, check.stdout)
                print("PASS  Lean rejected", label)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, "review/check.py"], cwd=ROOT, check=True)
    audit()
    if args.fresh:
        for module in MODULES:
            subprocess.run(["lake", "env", "leanchecker", "--fresh", "-v", module],
                           cwd=ROOT, check=True)
        print("PASS  fresh kernel replay for", len(MODULES), "modules")
