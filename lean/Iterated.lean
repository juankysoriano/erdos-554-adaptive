import Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The transfer step with a smaller cover. The hypothesis on the
game is explicit. No claim about the existence of the preparation
data is included in this module. -/

namespace Adaptive.Iterated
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
    (hl : 1 ≤ log (log K)) (hk : log (K : ℝ) ≤ √(K : ℝ))
    (hu : (s : ℝ) * (2*C*√(log K * log (log K))) ≤ √(K : ℝ)) :
    s ≤ K ∧ (s : ℝ)*log s ≤ K := by
  have hp : (1 : ℝ) < K := by exact_mod_cast hK
  have hlog := log_pos hp
  have hm : 1 ≤ log (K : ℝ) := by linarith [log_le_sub_one_of_pos hlog]
  have hsqrt : 1 ≤ √(log K * log (log K)) := by
    exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm hl)
  have h1 : 1 ≤ 2*C*√(log K * log (log K)) := by nlinarith
  have bound : (s : ℝ) ≤ √(K : ℝ) :=
    (le_mul_of_one_le_right (by positivity) h1).trans hu
  have sm : (s : ℝ) ≤ K := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ K by positivity)]
  have hslog := (log_le_log (by exact_mod_cast hs : (0 : ℝ) < s) sm).trans hk
  exact ⟨by exact_mod_cast sm,
    (mul_le_mul bound hslog (log_nonneg (by exact_mod_cast hs : (1 : ℝ) ≤ s))
      (sqrt_nonneg _)).trans (by rw [← sq, sq_sqrt (by positivity)])⟩

private theorem loss (hK : 2 ≤ K) (hs : 2 ≤ s) (hC : 1 ≤ C)
    (hl : 1 ≤ log (log K)) (hk : log (K : ℝ) ≤ √(K : ℝ))
    (hd : (d : ℝ) ≤ C*s*log (log s))
    (hu : (s : ℝ) * (2*C*√(log K * log (log K))) ≤ √(K : ℝ)) :
    (2*d*s : ℝ)*log ((K : ℝ)+1) ≤ K := by
  have hp : (1 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < C := by linarith
  have hsl := (scale_budget (by omega : 0 < s) hK hC hl hk hu).1
  have hls : 1 < (s : ℝ) := by exact_mod_cast hs
  have hll := log_le_log (log_pos hls)
    (log_le_log (by positivity : (0 : ℝ) < s) (show (s : ℝ) ≤ K by exact_mod_cast hsl))
  have hl' : log ((K : ℝ)+1) ≤ 2*log K := by
    have kk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h := log_le_log (by positivity : (0 : ℝ) < K+1)
      (show (K : ℝ)+1 ≤ (K : ℝ)^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hlog := log_pos hp
  have hlog' := log_pos (show (1 : ℝ) < K+1 by linarith)
  have hpos : 0 < log (log K) := by linarith
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ C*s))
  calc
    _ ≤ (2*(C*s*log (log K))*s)*(2*log K) := by gcongr
    _ ≤ (2*(C*s*log (log K))*s)*(2*log K)*C :=
      le_mul_of_one_le_right (by positivity) hC
    _ = ((s : ℝ) * (2*C*√(log K * log (log K))))^2 := by
      rw [mul_pow,mul_pow, sq_sqrt (mul_nonneg hlog.le hpos.le)]
      ring
    _ ≤ (√(K : ℝ))^2 := by gcongr
    _ = _ := sq_sqrt (by positivity)

private theorem logarithmic (hK : 2 ≤ K) (hs : 2 ≤ s)
    (hlm : 1 ≤ log (log K)) (hk : log (K : ℝ) ≤ √(K : ℝ)) (hC : 1 ≤ C)
    (hd : (d : ℝ) ≤ C*s*log (log s))
    (hu : (s : ℝ) * (2*C*√(log K * log (log K))) ≤ √(K : ℝ))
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
  have hl := log_nonneg (show (1 : ℝ) ≤ s by exact_mod_cast (show 1 ≤ s by omega))
  have h' := mul_le_mul_of_nonneg_left (factorial_estimate (by omega : 0 < s)) (Nat.cast_nonneg (α := ℝ) t)
  have h'' := mul_le_mul_of_nonneg_right htr.le hl
  linarith [loss hK hs hC hlm hk hd hu,(scale_budget (by omega : 0 < s) hK hC hlm hk hu).2]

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

private theorem large_logs :
    ∀ᶠ K : ℕ in atTop, 1 ≤ log (log K) ∧ log (K : ℝ) ≤ √(K : ℝ) := by
  have ht := tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).bound one_pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
    eventually_ge_atTop 2] with k hl hk h2
  have hp := log_pos (show (1 : ℝ) < k by exact_mod_cast h2)
  change ‖log (k : ℝ)‖ ≤ 1 * ‖(k : ℝ) ^ ((1 : ℝ)/2)‖ at hk
  rw [← sqrt_eq_rpow,Real.norm_eq_abs,abs_of_pos hp,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),one_mul] at hk
  exact ⟨hl,hk⟩

/-- Transferring a cover with at most C s log log s labels. -/
theorem triangle_lower (hC : 1 ≤ C)
    (cover : ∀ᶠ s : ℕ in atTop, ∃ d : ℕ, (d : ℝ) ≤ C*s*log (log s) ∧ Nonempty (Cover d s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop, ∃ n : ℕ,
      (c*√(K : ℝ)/√(log K * log (log K)))^K ≤ n ∧ Avoids K n := by
  have hc : 0 < C := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.1 cover
  refine ⟨1/(4*C*exp 3), by positivity, ?_⟩
  filter_upwards [large_scale hC (m+2),eventually_ge_atTop 2,large_logs] with K h hK hh
  let L : ℝ := √(log K * log (log K))
  let r := √(K : ℝ) / (2*C*L)
  let s := ⌊r⌋₊
  obtain ⟨hll,hk⟩ := hh
  have hl := log_pos (show (1 : ℝ) < K by exact_mod_cast hK)
  have hl' : 0 < log (log K) := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hL' : L ≤ log K := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hl.le, ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hl]) hl.le
  have h' : m+2 ≤ s := h.trans (Nat.floor_mono
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 2*C*L)
      (mul_le_mul_of_nonneg_left hL' (by positivity))))
  have hs : 2 ≤ s := by omega
  have hs' : 0 < s := by omega
  have hu : (s : ℝ) * (2*C*L) ≤ √(K : ℝ) :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by unfold r; positivity : 0 ≤ r))
  obtain ⟨d,hd,⟨g⟩⟩ := hm s (by omega)
  obtain ⟨n,hf,ha⟩ := finite_ramsey g (by omega : 0 < K) (Nat.mul_div_le K s)
  obtain ⟨hn,hlog⟩ := logarithmic hK hs hll hk hC hd hu hf (Nat.mul_div_le K s)
    (Nat.lt_div_mul_add hs')
  refine ⟨n,?_,ha⟩
  have hb : (1/(4*C*exp 3))*√(K : ℝ)/L ≤ (s : ℝ)/exp 3 := by
    have hr : r < (s : ℝ)+1 := Nat.lt_floor_add_one _
    have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs'
    have hbound : √(K : ℝ) ≤ 2*s*(2*C*L) :=
      (div_le_iff₀ (by positivity)).mp (show r ≤ 2*s by linarith)
    field_simp
    linarith
  have hk' : 0 < K := by omega
  refine (pow_le_pow_left₀ (by positivity) hb K).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rwa [log_pow,log_div (by positivity) (by positivity),log_exp]

end Adaptive.Iterated
