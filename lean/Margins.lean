import Tilt

/-! Numerical bounds for the finite reserve lemma. -/
namespace Adaptive.Reserve
open Finset Real
open scoped Classical
noncomputable section

variable {L l u m : ℕ}

private theorem choose_bound (hl : 1 ≤ l) (hu : l ≤ L) :
    (L.choose l : ℝ) ≤ exp (l * (1 + log ((L:ℝ) / l))) := by
  have hp : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (hl.trans hu)
  let x := (l : ℝ) / L
  have hx : 0 < x := div_pos hp hL
  have h1 : x^l * (L.choose l : ℝ) ≤ (x+1)^L := by
    rw [add_pow]
    have hb := single_le_sum (f := fun i => x^i * (1:ℝ)^(L-i) * (L.choose i : ℝ))
      (s := range (L+1)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hu))
    simpa only [one_pow,mul_one] using hb
  have h2 : (x+1)^L ≤ exp l := by
    have := pow_le_pow_left₀ (by positivity) (add_one_le_exp x) L
    rw [← exp_nat_mul,show (L:ℝ)*x=l by unfold x; field_simp] at this
    exact this
  apply le_of_mul_le_mul_left _ (pow_pos hx l)
  refine (h1.trans h2).trans_eq ?_
  rw [mul_add,mul_one,exp_add,exp_nat_mul _ l,exp_log (div_pos hL hp),
    mul_left_comm,← mul_pow,show x * ((L:ℝ)/l) = 1 by unfold x; field_simp,one_pow,mul_one]

theorem cost_nonneg (u m : ℕ) : 0 ≤ cost u m := by
  unfold cost
  positivity

private theorem cost_exp (u m : ℕ) : cost u m ≤ exp (u - (m:ℝ)/64) := by
  have h1 : (2:ℝ)^u ≤ exp u := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) u
    rwa [← exp_nat_mul,mul_one] at this
  have h2 : ((63:ℝ)/64)^m ≤ exp (-(m:ℝ)/64) := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 63/64)
      (by linarith [add_one_le_exp (-1/64)] : (63:ℝ)/64 ≤ exp (-1/64)) m
    rwa [← exp_nat_mul,show (m:ℝ)*(-1/64)=-(m:ℝ)/64 by ring] at this
  unfold cost
  rw [sub_eq_add_neg,← neg_div,exp_add]
  exact mul_le_mul h1 h2 (by positivity) (exp_pos _).le

/-- All subsets of size l of a fixed list together cost at most 16⁻ˡ. -/
theorem witness_cost (hl : 1 ≤ l) (hu : l ≤ L)
    (room : 4096*(l:ℝ)*(1 + log ((L:ℝ)/l)) ≤ m) :
    (L.choose l : ℝ) * cost l m ≤ ((1:ℝ)/16)^l := by
  have hp : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hlog := log_nonneg ((one_le_div hp).mpr (Nat.cast_le.mpr hu : (l:ℝ) ≤ L))
  have h := mul_le_mul (choose_bound hl hu) (cost_exp l m) (cost_nonneg _ _) (exp_pos _).le
  rw [← exp_add] at h
  have bound : exp (-4) ≤ 1 / 16 := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 4
    rw [← exp_nat_mul] at h4
    norm_num at h4
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  refine h.trans (le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le bound l))
  rw [← exp_nat_mul]
  apply exp_le_exp_of_le
  linarith [mul_nonneg hp.le hlog]

/-- The sum of the failure bounds for all witnesses in one list. -/
theorem witness_budget (L : ℕ) :
    8 * ∑ l ∈ Icc 1 L, ((1:ℝ)/16)^l ≤ 1 := by
  have inv : 15 * ∑ l ∈ Icc 1 L, ((1:ℝ)/16)^l + (1/16)^L = 1 := by
    induction L with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),pow_succ]
      linarith
  linarith [show (0:ℝ) ≤ (1/16)^L by positivity]

theorem signal_budget (h : 320 * u ≤ m) : 8 * u * cost u m ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have room : (320:ℝ) * u ≤ m := by exact_mod_cast h
  have first : (u:ℝ) ≤ exp u := by linarith [add_one_le_exp u]
  have three : (8:ℝ) ≤ exp 3 := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 3
    rw [← exp_nat_mul] at h3
    norm_num at h3
    exact h3
  apply (mul_le_mul (mul_le_mul three first (by positivity) (exp_pos _).le)
    (cost_exp u m) (cost_nonneg _ _) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_zero]
  exact exp_le_exp_of_le (by linarith)

end
end Adaptive.Reserve
