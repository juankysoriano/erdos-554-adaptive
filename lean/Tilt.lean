import Masked

/-! Exact counting with a product of one-coordinate weights.
The two reserved sets use colours zero and one of a uniform 32-colouring.
No probability space or independence assumptions are required. -/

namespace Adaptive.Reserve
open Finset
open scoped Classical
noncomputable section

variable {d u : ℕ}
abbrev Draw (d : ℕ) := Fin d → Fin 32

def marked (C : Finset (Fin 32)) (f : Draw d) : Finset (Fin d) :=
  univ.filter (fun i => f i ∈ C)

private theorem local_sum (C : Finset (Fin 32)) (z : ℝ) :
    (∑ a : Fin 32, if a ∈ C then z else 1) = 32 + C.card * (z-1) := by
  have split : ∀ a : Fin 32, (if a ∈ C then z else (1:ℝ)) =
      1 + (if a ∈ C then z-1 else 0) := by
    intro a
    split <;> ring
  simp_rw [split]
  rw [sum_add_distrib,← sum_filter,filter_univ_mem,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  norm_num

/-- Count a tilt of the number of hits on Y exactly. -/
theorem moment (Y : Finset (Fin d)) (C : Finset (Fin 32)) (z : ℝ) :
    ∑ f : Draw d, z ^ (Y ∩ marked C f).card =
      (Fintype.card (Draw d) : ℝ) * (1 + C.card * (z-1) / 32)^Y.card := by
  let w (i : Fin d) (a : Fin 32) := if i ∈ Y then (if a ∈ C then z else (1:ℝ)) else 1
  have points : ∀ f : Draw d, z ^ (Y ∩ marked C f).card = ∏ i, w i (f i) := by
    intro f
    have eq : Y ∩ marked C f = Y.filter (fun i => f i ∈ C) := by
      ext i
      simp [marked]
    rw [eq,← prod_const,prod_filter]
    unfold w
    rw [← prod_filter (s := univ) (fun i => i ∈ Y)
      (fun i => if f i ∈ C then z else (1:ℝ)),filter_univ_mem]
  have sums (i : Fin d) : ∑ a, w i a =
      32 * (if i ∈ Y then 1 + C.card * (z-1) / 32 else 1) := by
    by_cases h : i ∈ Y
    · simp only [w,ite_eq_left h,local_sum]
      ring
    simp [w,h]
  simp_rw [points]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 32) w]
  simp_rw [sums]
  rw [prod_mul_distrib,← prod_filter,filter_univ_mem,prod_const,prod_const,
      card_univ,Fintype.card_fin]
  simp [Draw]

def misses (Y : Finset (Fin d)) (c : Fin 32) (u : ℕ) : Finset (Draw d) :=
  univ.filter fun f => (Y ∩ marked {c} f).card < u

def tooBig (d : ℕ) : Finset (Draw d) :=
  univ.filter fun f => d < 4 * (marked {0,1} f).card

private theorem tilt_bound {X : Type} [Fintype X] (S : Finset X)
    (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (a : ℝ) (low : ∀ x ∈ S, a ≤ w x) :
    (S.card : ℝ) * a ≤ ∑ x, w x := by
  calc
    _ = ∑ _x ∈ S, a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, w x := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nn x)

def cost (u m : ℕ) : ℝ := 2^u * ((63:ℝ)/64)^m

theorem misses_bound (Y : Finset (Fin d)) (c : Fin 32) (u : ℕ) :
    ((misses Y c u).card : ℝ) ≤ (Fintype.card (Draw d) : ℝ) * cost u Y.card := by
  have h := tilt_bound (misses Y c u) (fun f => ((1:ℝ)/2)^(Y ∩ marked {c} f).card)
    (fun _ => by positivity) ((1/2)^u) (fun f hf =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hf).2.le)
  rw [moment Y {c} (1/2),card_singleton,
      show 1+((1:ℕ):ℝ)*(1/2-1)/32=63/64 by norm_num,one_div,inv_pow,← div_eq_mul_inv] at h
  have := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^u)).mp h
  unfold cost
  exact this.trans_eq (by ring)

private theorem size_cost (hd : 16 ≤ d) :
    4 * ((17:ℝ)/16)^d ≤ 2^(d/4+1) := by
  let k := d / 4 + 1
  have hk : 5 ≤ k := by unfold k; omega
  have a : ((17:ℝ)/16)^d ≤ ((3:ℝ)/2)^k := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 17/16)
      (show d ≤ 4*k by unfold k; omega)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have small : 4 * ((3:ℝ)/4)^k ≤ 1 := by
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hk
    linarith
  calc
    _ ≤ 4 * ((3:ℝ)/2)^k := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = (4 * ((3:ℝ)/4)^k) * (2:ℝ)^k := by
      rw [mul_assoc,← mul_pow,show ((3:ℝ)/4)*2=3/2 by norm_num]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right small
        (by positivity : 0 ≤ (2:ℝ)^k)

theorem tooBig_bound (hd : 16 ≤ d) :
    4 * ((tooBig d).card : ℝ) ≤ (Fintype.card (Draw d) : ℝ) := by
  have h := tilt_bound (tooBig d) (fun f => (2:ℝ)^(univ ∩ marked {0,1} f).card)
    (fun _ => by positivity) (2^(d/4+1)) (by
      intro f hf
      rw [univ_inter]
      have big := (mem_filter.mp hf).2
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  have count : ({0,1} : Finset (Fin 32)).card = 2 := by decide
  rw [moment univ {0,1} 2,count,card_univ,Fintype.card_fin,
    show 1+((2:ℕ):ℝ)*(2-1)/32=17/16 by norm_num] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(d/4+1))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (size_cost hd) (by positivity)

theorem marked_pair (f : Draw d) :
    Disjoint (marked {0} f) (marked {1} f) ∧
    (marked {0,1} f).card = (marked {0} f).card + (marked {1} f).card := by
  have none : Disjoint (marked {0} f) (marked {1} f) := by
    apply disjoint_left.mpr
    intro i hi hj
    have a : f i = 0 := by simpa [marked] using hi
    have b : f i = 1 := by simpa [marked] using hj
    exact (by decide : (0 : Fin 32) ≠ 1) (a.symm.trans b)
  refine ⟨none,?_⟩
  rw [← card_union_of_disjoint none]
  congr 1
  ext i
  simp [marked]

end
end Adaptive.Reserve
