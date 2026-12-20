import Tables
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
After the signal, some labels are unavailable. The party applying the
record strategy need not know which mask was chosen. A record is retained
if the word misses for any of the possible masks.
-/

namespace Adaptive.Masked
open Fintype Real Tables Records

variable {d j a m r n : ℕ} {Y U H : Type} [Fintype Y] [Fintype U]
abbrev Word (d j : ℕ) := Fin d → Fin j

/-- All words missing on at least one of the eligible coordinate lists. -/
def bad (E : Y → U → (Fin m ↪ Fin d)) (y : Y → Word d j) (z : Y) :
    Finset (Word d j) :=
  Finset.univ.biUnion fun u =>
    Finset.univ.filter fun F => ∀ i, F (E z u i) ≠ y z (E z u i)

omit [Fintype Y] in
theorem mem_bad {E : Y → U → (Fin m ↪ Fin d)} {y : Y → Word d j} {z : Y} {F : Word d j} :
    F ∈ bad E y z ↔ ∃ u, ∀ i, F (E z u i) ≠ y z (E z u i) := by
  simp [bad]

private theorem ratio (hj : 1 < j)
    (hm : ((a : ℝ)+3)*j*log j ≤ m) :
    j^(a+3) * (j-1)^m ≤ j^m := by
  have hp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have ho : (1 : ℝ) < j := by exact_mod_cast hj
  have hb : log ((j : ℝ)-1) ≤ log j - 1/j := by
    have h := log_le_sub_one_of_pos
      (div_pos (show (0 : ℝ) < j-1 by linarith) hp)
    rw [log_div (by linarith) hp.ne',sub_div,div_self hp.ne'] at h
    linarith
  have hh : ((a : ℝ)+3)*log j ≤ m/j := by
    apply (le_div_iff₀ hp).mpr
    linarith
  have hp' : (0 : ℝ) < j-1 := by linarith
  have h : (j : ℝ)^(a+3) * ((j : ℝ)-1)^m ≤ (j : ℝ)^m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    rw [div_eq_mul_inv] at hh hb
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m)]
  have he : (((j-1 : ℕ) : ℝ)) = (j : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  rw [← he] at h
  exact_mod_cast h

omit [Fintype Y] in
private theorem capacity (E : Y → U → (Fin m ↪ Fin d)) (y : Y → Word d j)
    (hj : 1 < j) (hm : ((a : ℝ)+3)*j*log j ≤ m) (hu : card U ≤ j^3) (z : Y) :
    (bad E y z).card * j^a ≤ card (Word d j) := by
  let boxes (u : U) := Finset.univ.filter fun F : Word d j =>
    ∀ i, F (E z u i) ≠ y z (E z u i)
  have hc : (bad E y z).card * j^m ≤ card U * (j^d * (j-1)^m) := by
    have h := Nat.mul_le_mul_right (j^m) (Finset.card_biUnion_le
      (s := Finset.univ) (t := boxes))
    rw [Finset.sum_mul] at h
    refine h.trans ((Finset.sum_le_sum
      (g := fun _ => j^d * (j-1)^m) ?_).trans (by simp))
    intro u _
    have w := word_bound (E z u) (y z)
    rw [card_fin,card_fin] at w
    exact w
  rw [card_pi_const,card_fin]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j^m by exact Nat.pow_pos (by omega))
  calc
    _ = (bad E y z).card * j^m * j^a := by ac_rfl
    _ ≤ (j^3 * (j^d * (j-1)^m)) * j^a :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hu))
    _ = j^d * (j^(a+3) * (j-1)^m) := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (ratio hj hm)

private theorem paid {p l w b : ℕ} (hj : 1 < j) (hw : 0 < w)
    (nb : b * j^a ≤ w) (hy : card Y ≤ j^d) (margin : d+p < a*l) :
    card Y * j^p * b^l < w^l := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (j^(a*l)))
  calc
    _ = card Y * j^p * (b*j^a)^l := by rw [mul_pow,← pow_mul]; ac_rfl
    _ ≤ j^(d+p) * w^l := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hy) (Nat.pow_le_pow_left nb l)
    _ < j^(a*l) * w^l := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hj margin)
      (Nat.pow_pos hw)
    _ = _ := mul_comm _ _

omit [Fintype Y] in
private theorem budget (E : Y → U → (Fin m ↪ Fin d)) (y : Y → Word d j)
    (hj : 1 < j) (hm : ((a : ℝ)+3)*j*log j ≤ m) (hu : card U ≤ j^3) :
    ∃ b, (∀ z, (bad E y z).card ≤ b) ∧ b * j^a ≤ card (Word d j) := by
  have hp : 0 < j^a := Nat.pow_pos (by omega)
  exact ⟨card (Word d j) / j^a, fun z => (Nat.le_div_iff_mul_le hp).mpr
    (capacity E y hj hm hu z), Nat.div_mul_le_self _ _⟩

theorem ordered (E : Y → U → (Fin m ↪ Fin d)) (y : Y → Word d j)
    (hj : 1 < j) (hm : ((a : ℝ)+3)*j*log j ≤ m)
    (hu : card U ≤ j^3) (hy : card Y ≤ j^d) (hr : 1 ≤ r)
    (margin : d+2*((r+1)^n-1) < a*((r+1)^n)) :
    ∃ F : (Fin n → Fin j) → Word d j, ∀ z, CanHit r n {h | F h ∈ bad E y z} := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0,by omega⟩⟩
  obtain ⟨b,hb,hb'⟩ := budget E y hj hm hu
  have hc := paid hj card_pos hb' hy margin
  apply hit_survivors hr (fun z _ => bad E y z) (fun z _ => hb z)
  rwa [card_fin]

theorem heavy [Fintype H] [DecidableEq H] {L p : ℕ}
    (E : Y → U → (Fin m ↪ Fin d)) (y : Y → Word d j)
    (hj : 1 < j) (hm : ((a : ℝ)+3)*j*log j ≤ m)
    (hu : card U ≤ j^3) (hy : card Y ≤ j^d) (hh : card H ≤ j^p)
    (margin : d+p*L < a*L) :
    ∃ F : H → Word d j, ∀ z, (Finset.univ.filter fun h => F h ∈ bad E y z).card < L := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0,by omega⟩⟩
  obtain ⟨b,hb,hb'⟩ := budget E y hj hm hu
  have hc := paid hj card_pos hb' hy margin
  rw [pow_mul j p] at hc
  apply short_list (fun z _ => bad E y z) (fun z _ => hb z)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh L))) hc

end Adaptive.Masked
