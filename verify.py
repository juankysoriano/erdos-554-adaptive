"""Audit the Lean proofs after lake build and exercise finite examples.

Use --fresh to replay all local modules in separate kernel environments.
The two asymptotic transfers assume the respective game hypotheses.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = "Records Cover Blocks Packing Ramsey Asymptotic Tables Masked Lift Reading Assembly Result Compact Short Allocation Giant Iterated Tilt Margins Reserve Family Audit554".split()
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
    "Adaptive.Compact.obstruction",
    "Adaptive.Compact.nodes_mul",
    "Adaptive.Compact.count",
    "Adaptive.Compact.hit_survivors",
    "Adaptive.Short.select",
    "Adaptive.Short.implement",
    "Adaptive.Allocation.allocate",
    "Adaptive.Allocation.Expands.picks",
    "Adaptive.Allocation.Expands.bad_mass",
    "Adaptive.Giant.error_cost",
    "Adaptive.Giant.demand_cost",
    "Adaptive.Giant.line",
    "Adaptive.Giant.win",
    "Adaptive.Iterated.triangle_lower",
    "Adaptive.Reserve.moment",
    "Adaptive.Reserve.misses_bound",
    "Adaptive.Reserve.tooBig_bound",
    "Adaptive.Reserve.witness_cost",
    "Adaptive.Reserve.witness_budget",
    "Adaptive.Reserve.signal_budget",
    "Adaptive.Reserve.witness_bound",
    "Adaptive.Reserve.signal_bound",
    "Adaptive.Reserve.half_bad",
    "Adaptive.Reserve.after_draw",
    "Adaptive.Reserve.lemma_six",
}
PROBE = """import Result
import Iterated
import Compact
import Family
open Adaptive
example : (2 + 1)^4 = (81 : ℕ) := by norm_num
example : (4 : ℕ) + 2 * ((1+1)^3-1) < 3 * ((1+1)^3) := by norm_num
example : ¬ Split (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) 0 :=
  fun h => h.1 rfl
example {C : ℝ} (hc : 1 ≤ C) (h : ∀ᶠ s in Filter.atTop, Prepared C s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∃ n : ℕ,
    (c * Real.sqrt k / Real.log k)^k ≤ n ∧ Avoids k n := from_preparations hc h
example : Adaptive.Compact.nodes 2 3 = 13 := by rfl
example {C : ℝ} (hc : 1 ≤ C) (h : ∀ᶠ s : ℕ in Filter.atTop, ∃ d : ℕ,
    (d : ℝ) ≤ C*s*Real.log (Real.log s) ∧ Nonempty (Cover d s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∃ n : ℕ,
    (c * Real.sqrt k / Real.sqrt (Real.log k * Real.log (Real.log k)))^k ≤ n ∧
    Avoids k n := Iterated.triangle_lower hc h
example {I J : Type} [Fintype I] [Fintype J] {L U d j : ℕ}
    (W : I → Finset (Fin d)) (G : J → Finset (Fin d)) (hd : 16 ≤ d)
    (hw : Reserve.Expands W L) (hg : ∀ i, 320 * U ≤ (G i).card)
    (room : (Fintype.card I+1)^L * (Fintype.card J+1)^U < 2^(j^3)) :
    ∃ P : Fin (j^3) → Reserve.Pair d,
      ∀ R : Finset I, R.card ≤ L → ∀ T : Finset J, T.card ≤ U →
        ∃ i, Reserve.Represents R W (P i).H ∧ Reserve.Represents T G (P i).S :=
  Reserve.lemma_six W G hd hw hg room
example : Reserve.cost 1 2 = 3969/2048 := by norm_num [Reserve.cost]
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
        axioms = ("[propext]" if name in {"Adaptive.Rule.separates", "Adaptive.Compact.nodes_mul"}
                  else "[propext, Classical.choice, Quot.sound]")
        expected.add(f"'{name}' depends on axioms: {axioms}")
    lines = result.stdout.strip().splitlines()
    require(len(lines) == len(expected) and set(lines) == expected, result.stdout)
    print(result.stdout.strip())
    print("PASS ", len(lines), "axiom checks")
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "Probe.lean"
        for label, src in [
            ("both transfers, finite Lemma 6 and numerical checks", PROBE),
            ("wrong leaf count", PROBE.replace("81 :", "80 :")),
            ("wrong mask weight", PROBE.replace("3969/2048", "3968/2048")),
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
    subprocess.run([sys.executable, "review/iterated.py"], cwd=ROOT, check=True)
    audit()
    if args.fresh:
        for module in MODULES:
            subprocess.run(["lake", "env", "leanchecker", "--fresh", "-v", module],
                           cwd=ROOT, check=True)
        print("PASS  fresh kernel replay for", len(MODULES), "modules")
