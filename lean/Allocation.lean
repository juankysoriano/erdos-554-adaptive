import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Each request i needs w i distinct labels. Different requests must
    use disjoint sets. The Hall condition only uses subsets of requests. -/

namespace Adaptive.Allocation
open Finset
variable {I A : Type} [DecidableEq I] [DecidableEq A] {B : ℕ}

structure Picks (w : I → ℕ) (W : I → Finset A) (R : Finset I) where
  chosen : I → Finset A
  exact_size : ∀ i ∈ R, (chosen i).card = w i
  allowed : ∀ i, chosen i ⊆ W i
  separate : ∀ i j x, x ∈ chosen i → x ∈ chosen j → i = j

theorem allocate (w : I → ℕ) (W : I → Finset A) (R : Finset I)
    (room : ∀ S ⊆ R, ∑ i ∈ S, w i ≤ (S.biUnion W).card) :
    Nonempty (Picks w W R) := by
  classical
  let L : Finset (Σ i, Fin (w i)) := R.sigma fun i => univ
  let family (p : ↥L) := W p.val.fst
  have hall : ∀ S : Finset ↥L, S.card ≤ (S.biUnion family).card := by
    intro S
    let T := S.image fun p => p.val.fst
    have sub : T ⊆ R := by
      intro i hi
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      exact (mem_sigma.mp p.property).1
    have inj : S.card ≤ (T.sigma fun i => (univ : Finset (Fin (w i)))).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro p hp
        exact mem_sigma.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_univ _⟩
      exact Subtype.val_injective.injOn
    simp only [card_sigma,card_univ,Fintype.card_fin] at inj
    have h := inj.trans (room T sub)
    rw [show T = S.image (fun p => p.val.fst) from rfl, image_biUnion] at h
    exact h
  obtain ⟨f,hf,hw⟩ := (all_card_le_biUnion_card_iff_existsInjective' family).mp hall
  let copy (i : I) (hi : i ∈ R) (u : Fin (w i)) : ↥L :=
    ⟨⟨i,u⟩,mem_sigma.mpr ⟨hi,mem_univ _⟩⟩
  let choose (i : I) := if hi : i ∈ R then
      univ.image (fun u => f (copy i hi u)) else ∅
  refine ⟨⟨choose, ?_, ?_, ?_⟩⟩
  · intro i hi
    have inj : Function.Injective (fun u => f (copy i hi u)) := by
      intro u v he
      have hh := congrArg Subtype.val (hf he)
      simpa [copy] using hh
    simp only [choose,dite_eq_left hi,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i x hx
    by_cases hi : i ∈ R
    · simp only [choose,dite_eq_left hi,mem_image] at hx
      obtain ⟨u,_,rfl⟩ := hx
      exact hw (copy i hi u)
    simp [choose,hi] at hx
  · intro i j x hx hy
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · simp only [choose,dite_eq_left hi,mem_image] at hx
        simp only [choose,dite_eq_left hj,mem_image] at hy
        obtain ⟨u,_,hu⟩ := hx
        obtain ⟨v,_,hv⟩ := hy
        exact congrArg (fun p : ↥L => p.val.fst) (hf (hu.trans hv.symm))
      simp [choose,hj] at hy
    simp [choose,hi] at hx

structure Expands (B : ℕ) (w : I → ℕ) (W : I → Finset A) : Prop where
  size : ∀ i, (W i).card ≤ 2*w i
  grow : ∀ S : Finset I, (∑ i ∈ S, w i) ≤ B →
    3*(∑ i ∈ S, w i) ≤ 2*(S.biUnion W).card

variable {w : I → ℕ} {W : I → Finset A}

theorem Expands.picks (h : Expands B w W) (R : Finset I)
    (paid : ∑ i ∈ R, w i ≤ B) : Nonempty (Picks w W R) := by
  refine allocate w W R fun S hs => ?_
  have e := h.grow S ((sum_le_sum_of_subset hs).trans paid)
  omega

/-- All indices with at least their weight in the same exceptional set
    have combined cost at most twice the size of that set. -/
theorem Expands.bad_mass (h : Expands B w W) (Z : Finset A)
    (step : ∀ i, w i + 2*Z.card ≤ B) (S : Finset I)
    (bad : ∀ i ∈ S, w i ≤ (W i ∩ Z).card) : ∑ i ∈ S, w i ≤ 2*Z.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have prev := ih (fun j hj => bad j (mem_insert_of_mem hj))
    let S := insert i T
    have paid : ∑ j ∈ S, w j ≤ B := by
      rw [show S = insert i T from rfl, sum_insert hi]
      exact (Nat.add_le_add_left prev _).trans (step i)
    change ∑ j ∈ S, w j ≤ 2*Z.card
    have excess : (S.biUnion fun i => W i \ Z).card ≤ ∑ i ∈ S, w i := by
      refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
      have hl := bad i hi
      have hu := h.size i
      have hs := card_sdiff_add_card_inter (W i) Z
      omega
    have sub : S.biUnion W ⊆ Z ∪ S.biUnion (fun i => W i \ Z) := by
      intro x hx
      obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hx
      by_cases hz : x ∈ Z
      · exact mem_union_left _ hz
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hu,hz⟩⟩)
    have upper := (card_le_card sub).trans (card_union_le _ _)
    have lower := h.grow S paid
    omega

end Adaptive.Allocation
