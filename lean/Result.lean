import Asymptotic
import Assembly

/-! Conditional theorem combining the finite assembly and asymptotic transfer.
The inputs below are supplied by the probabilistic construction in the text.
-/

namespace Adaptive
open Filter Real

/-- Precisely what the preparation lemmas and size estimates must supply. -/
def Prepared (C : ℝ) (s : ℕ) : Prop :=
  ∃ d L n m r b a p h u : ℕ, (d : ℝ) ≤ C*s*log s ∧
    h ≤ s^p ∧ u ≤ s^3 ∧ Budget d s L n m r b a p ∧
    Nonempty (Preparation (Fin h) (Fin u) d s L n m r b)

theorem from_preparations {C : ℝ} (hc : 1 ≤ C)
    (ready : ∀ᶠ s in atTop, Prepared C s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ,
      (c*√(k : ℝ)/log k)^k ≤ n ∧ Avoids k n := by
  apply triangle_lower hc
  filter_upwards [ready] with s h
  obtain ⟨d,L,n,m,r,b,a,p,H,U,size,bh,bu,limit,⟨B⟩⟩ := h
  exact ⟨d,size,B.assemble limit (by simpa using bu) (by simpa using bh)⟩

end Adaptive
