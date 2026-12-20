import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Pack t-subsets by a maximal separated family. A small subset of the
palette is described by d optional letters. Two such descriptions
determine a block within distance d of a given centre.
-/

namespace Adaptive.Packing
open Finset
variable {C : Type} [Fintype C] [DecidableEq C] {d t k : ℕ}

theorem binomial (k t : ℕ) (hk : 0 < k) : k ^ t ≤ (k*t).choose t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : k*t ≤ k*(t+1) - 1 := by rw [Nat.mul_succ]; omega
    have e : (k*(t+1) - 1) + 1 = k*(t+1) := by rw [Nat.mul_succ]; omega
    have hc := Nat.add_one_mul_choose_eq (k*(t+1)-1) t
    rw [e] at hc
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
    rw [← hc, pow_succ, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose t h))

private def readSet (f : Fin d → Option C) : Finset C :=
  univ.filter fun c => some c ∈ univ.image f

private theorem represents (S : Finset C) (h : S.card ≤ d) :
    ∃ f : Fin d → Option C, readSet f = S := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin d) by simpa using h)
  let f : Fin d → Option C := fun i =>
    if u : ∃ t, e t = i then some u.choose.val else none
  refine ⟨f, ?_⟩
  ext c
  simp only [readSet, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i,hi⟩
    dsimp [f] at hi
    split at hi
    · exact Option.some.inj hi ▸ Subtype.property _
    · contradiction
  · intro hc
    let x : ↥S := ⟨c,hc⟩
    have he : ∃ y, e y = e x := ⟨x, rfl⟩
    exact ⟨e x, by dsimp [f]; rw [dite_eq_left he, e.injective he.choose_spec]⟩

private def ball (d : ℕ) (S : Finset C) :=
  univ.image fun z : (Fin d → Option C) × (Fin d → Option C) =>
    (S \ readSet z.1) ∪ readSet z.2

private theorem ball_card (d : ℕ) (S : Finset C) :
    (ball d S).card ≤ (Fintype.card C+1)^(2*d) := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_option,
      Nat.two_mul, pow_add]

private theorem nearby {S T : Finset C} (hl : (S \ T).card ≤ d)
    (hr : (T \ S).card ≤ d) : T ∈ ball d S := by
  obtain ⟨f,hf⟩ := represents _ hl
  obtain ⟨g,hg⟩ := represents _ hr
  refine mem_image.mpr ⟨(f,g), mem_univ _, ?_⟩
  dsimp only
  rw [hf,hg,sdiff_sdiff_self_left,inter_comm,union_comm,sdiff_union_inter]

def Apart (d : ℕ) (D : Finset (Finset C)) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, A ≠ B → d ≤ (A \ B).card

omit [Fintype C] in
private theorem maximal (X : Finset (Finset C)) (d : ℕ) :
    ∃ D ⊆ X, Apart d D ∧ ∀ T ∈ X, Apart d (insert T D) → T ∈ D := by
  classical
  let W := X.powerset.filter (Apart d)
  have he : (∅ : Finset (Finset C)) ∈ W :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Apart]⟩
  obtain ⟨D,hD,hm⟩ := W.exists_max_image Finset.card ⟨∅,he⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hD
  have sub := mem_powerset.mp hsub
  refine ⟨D,sub,hsep,fun T ht ha => ?_⟩
  by_contra hn
  have h := hm (insert T D) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ht sub),ha⟩)
  rw [card_insert_of_notMem hn] at h
  omega

theorem pack (P : Finset C) (hp : P.card = k*t) (hk : 0 < k) (d : ℕ) :
    ∃ D ⊆ P.powersetCard t, Apart d D ∧
      k^t ≤ D.card * (Fintype.card C+1)^(2*d) := by
  obtain ⟨D,hD,hd,hm⟩ := maximal (P.powersetCard t) d
  refine ⟨D,hD,hd,?_⟩
  have inc : P.powersetCard t ⊆ D.biUnion (ball d) := by
    intro T ht
    by_contra hn
    have dist (S : Finset C) (hs : S ∈ D) : d < (S \ T).card ∧ d < (T \ S).card := by
      have e : (S \ T).card = (T \ S).card := by
        rw [card_sdiff,card_sdiff,inter_comm,(mem_powersetCard.mp ht).2,
          (mem_powersetCard.mp (hD hs)).2]
      have h : d < (S \ T).card := by
        by_contra! hle
        exact hn (mem_biUnion.mpr ⟨S,hs,nearby hle (by rwa [← e])⟩)
      exact ⟨h,e ▸ h⟩
    have hnew : Apart d (insert T D) := by
      intro A ha B hb hne
      rcases mem_insert.mp ha with h | hA <;> rcases mem_insert.mp hb with g | hB
      · exact False.elim (hne (h.trans g.symm))
      · subst A
        exact (dist B hB).2.le
      · subst B
        exact (dist A hA).1.le
      · exact hd A hA B hB hne
    have mem := hm T ht hnew
    exact hn (mem_biUnion.mpr ⟨T,mem,nearby (by simp) (by simp)⟩)
  calc
    k^t ≤ (P.powersetCard t).card := by rw [card_powersetCard,hp]; exact binomial k t hk
    _ ≤ (D.biUnion (ball d)).card := card_le_card inc
    _ ≤ ∑ S ∈ D, (ball d S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ D, (Fintype.card C+1)^(2*d) := sum_le_sum fun S _ => ball_card d S
    _ = _ := by simp

end Adaptive.Packing
