import Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Transfer an O(s log s) cover to a lower bound for all sufficiently
large palette sizes. The hypothesis on existence of covers is explicit. -/

namespace Adaptive
open Real Filter

variable {K s d n t : ℕ} {C : ℝ}

private theorem factorial_estimate (hs : 0 < s) :
    (s : ℝ) * log s - s ≤ log s.factorial := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have h := Real.pow_div_factorial_le_exp (s : ℝ) hp.le s
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hl := log_le_log (by positivity) h
  rw [log_div (by positivity) hf.ne',log_exp,log_pow] at hl
  linarith

private theorem scale_budget (hs : 0 < s) (hK : 2 ≤ K) (hC : 1 ≤ C)
    (hu : (s : ℝ) * (2*C*log K) ≤ √(K : ℝ)) :
    s ≤ K ∧ (s : ℝ)*log s ≤ K := by
  have hp : (1 : ℝ) < K := by exact_mod_cast hK
  have hl : 1 ≤ log (K : ℝ) * 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ K by exact_mod_cast hK)]
  have lpos := log_pos hp
  have h1 : 1 ≤ 2*C*log K := by nlinarith
  have sqrtle : √(K : ℝ) ≤ (K : ℝ) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ K by positivity)]
  have bound : (s : ℝ) ≤ K :=
    (le_mul_of_one_le_right (by positivity) h1).trans (hu.trans sqrtle)
  refine ⟨by exact_mod_cast bound, ?_⟩
  have hlog := log_le_log (by exact_mod_cast hs : (0 : ℝ) < s) bound
  exact (mul_le_mul_of_nonneg_left (show log s ≤ 2*C*log K by nlinarith)
    (by positivity : (0 : ℝ) ≤ s)).trans (hu.trans sqrtle)

private theorem loss (hK : 2 ≤ K) (hs : 0 < s) (hC : 1 ≤ C)
    (hd : (d : ℝ) ≤ C*s*log s)
    (hu : (s : ℝ) * (2*C*log K) ≤ √(K : ℝ)) :
    (2*d*s : ℝ)*log ((K : ℝ)+1) ≤ K := by
  have hp : (1 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < C := by linarith
  have hsl := (scale_budget hs hK hC hu).1
  have hl := log_le_log (by exact_mod_cast hs : (0 : ℝ) < s)
    (show (s : ℝ) ≤ K by exact_mod_cast hsl)
  have hl' : log ((K : ℝ)+1) ≤ 2*log K := by
    have kk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h := log_le_log (by positivity : (0 : ℝ) < K+1)
      (show (K : ℝ)+1 ≤ (K : ℝ)^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hlog := log_pos hp
  have hlog' := log_pos (show (1 : ℝ) < K+1 by linarith)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ C*s))
  calc
    _ ≤ (2*(C*s*log K)*s)*(2*log K) := by gcongr
    _ ≤ C*((2*log K*s)^2) * C := by
      rw [show (2*(C*s*log K)*s)*(2*log K) = C*((2*log K*s)^2) by ring]
      exact le_mul_of_one_le_right (by positivity) hC
    _ = ((s : ℝ) * (2*C*log K))^2 := by ring
    _ ≤ (√(K : ℝ))^2 := by gcongr
    _ = _ := sq_sqrt (by positivity)

private theorem logarithmic (hK : 2 ≤ K) (hs : 0 < s) (hC : 1 ≤ C)
    (hd : (d : ℝ) ≤ C*s*log s)
    (hu : (s : ℝ) * (2*C*log K) ≤ √(K : ℝ))
    (hf : s.factorial^t ≤ n*(K+1)^(2*d*s))
    (ht : s*t ≤ K) (hr : K < t*s+s) :
    0 < n ∧ (K : ℝ) * (log s - 3) ≤ log n := by
  have hn : 0 < n := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    rw [h0,zero_mul] at hf
    exact (Nat.not_lt_of_ge hf) (Nat.pow_pos (Nat.factorial_pos s))
  refine ⟨hn, ?_⟩
  have hf' : (s.factorial : ℝ)^t ≤ n*((K : ℝ)+1)^(2*d*s) := by exact_mod_cast hf
  have hfpos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h := log_le_log (by positivity) hf'
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  have htl : (s : ℝ)*t ≤ K := by exact_mod_cast ht
  have htr : (K : ℝ) < t*s+s := by exact_mod_cast hr
  have hl := log_nonneg (show (1 : ℝ) ≤ s by exact_mod_cast hs)
  have h' := mul_le_mul_of_nonneg_left (factorial_estimate hs) (Nat.cast_nonneg (α := ℝ) t)
  have h'' := mul_le_mul_of_nonneg_right htr.le hl
  linarith [loss hK hs hC hd hu,(scale_budget hs hK hC hu).2]

private theorem large_scale (hC : 1 ≤ C) (m : ℕ) :
    ∀ᶠ K : ℕ in atTop, m ≤ ⌊√(K : ℝ) / (2*C*log K)⌋₊ := by
  have hc : 0 < C := by linarith
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).bound
    (show 0 < (2*C*((m : ℝ)+1))⁻¹ by positivity)
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [t,eventually_ge_atTop 2] with k hk h2
  have hp := log_pos (show (1 : ℝ) < k by exact_mod_cast h2)
  change ‖log (k : ℝ)‖ ≤ _ * ‖(k : ℝ) ^ ((1 : ℝ)/2)‖ at hk
  rw [← sqrt_eq_rpow,Real.norm_eq_abs,abs_of_pos hp,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),← div_eq_inv_mul] at hk
  have hh := (le_div_iff₀ (by positivity)).mp hk
  exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hc hp]))

/-- Analytic transfer theorem. The sole Ramsey input is a two-sided
    cover on at most C s log s labels for all sufficiently large s. -/
theorem triangle_lower (hC : 1 ≤ C)
    (cover : ∀ᶠ s : ℕ in atTop, ∃ d : ℕ, (d : ℝ) ≤ C*s*log s ∧ Nonempty (Cover d s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop, ∃ n : ℕ,
      (c*√(K : ℝ)/log K)^K ≤ n ∧ Avoids K n := by
  have hc : 0 < C := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 cover
  refine ⟨1/(4*C*exp 3), by positivity, ?_⟩
  filter_upwards [large_scale hC (m+1),eventually_ge_atTop 2] with K h hK
  let r := √(K : ℝ) / (2*C*log K)
  let s := ⌊r⌋₊
  change m+1 ≤ s at h
  have hs : 0 < s := by omega
  have hl := log_pos (show (1 : ℝ) < K by exact_mod_cast hK)
  have hu : (s : ℝ) * (2*C*log K) ≤ √(K : ℝ) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by unfold r; positivity : 0 ≤ r))
  obtain ⟨d,hd,⟨g⟩⟩ := hm s (by omega)
  obtain ⟨n,hf,ha⟩ := finite_ramsey g (by omega : 0 < K) (Nat.mul_div_le K s)
  obtain ⟨hn,hlog⟩ := logarithmic hK hs hC hd hu hf (Nat.mul_div_le K s)
    (Nat.lt_div_mul_add hs)
  refine ⟨n,?_,ha⟩
  have hb : (1/(4*C*exp 3))*√(K : ℝ)/log K ≤ (s : ℝ)/exp 3 := by
    have hr : r < (s : ℝ)+1 := Nat.lt_floor_add_one _
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h' : √(K : ℝ) ≤ 2*s*(2*C*log K) :=
      (div_le_iff₀ (by positivity)).mp (show r ≤ 2*s by linarith)
    field_simp
    linarith
  have hk : 0 < K := by omega
  refine (pow_le_pow_left₀ (by positivity) hb K).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rwa [log_pow,log_div (by positivity) (by positivity),log_exp]

end Adaptive
