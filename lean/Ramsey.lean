import Blocks
import Packing
import Mathlib.Data.Nat.Find

/-!
The forward reduction from a cover to a Ramsey lower bound.
Use the same number of blocks at a given step for every residual palette.
-/

namespace Adaptive
open Fintype

variable {K s d t : ℕ}

private theorem uniform (K d t j : ℕ) :
    ∃ m : ℕ, (j+1)^t ≤ m*(K+1)^(2*d) ∧
      ∀ P : Finset (Fin K), P.card = (j+1)*t →
        ∃ S : Fin m → Finset (Fin K),
          (∀ i, S i ⊆ P ∧ (S i).card = t) ∧
          ∀ i l, i ≠ l → d ≤ (S i \ S l).card := by
  have pos : 1 ≤ (K+1)^(2*d) := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos _))
  have h : ∃ m, (j+1)^t ≤ m*(K+1)^(2*d) :=
    ⟨(j+1)^t, by simpa using Nat.mul_le_mul_left ((j+1)^t) pos⟩
  refine ⟨Nat.find h, Nat.find_spec h, fun P hp => ?_⟩
  obtain ⟨D,hD,ha,hsize⟩ := Packing.pack P hp (Nat.succ_pos j) d
  rw [card_fin] at hsize
  have le : card (Fin (Nat.find h)) ≤ card ↥D := by
    rw [card_fin,card_coe]
    exact Nat.find_min' h hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun i => (e i).val, fun i => Finset.mem_powersetCard.mp (hD (e i).property), ?_⟩
  intro i l ne
  exact ha (e i) (e i).property (e l) (e l).property
    (fun he => ne (e.injective (Subtype.ext he)))

private theorem stages (game : Cover d s) (hK : 0 < K) (j : ℕ) (hj : j ≤ s) (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V),
      j.factorial^t ≤ card V * ((K+1)^(2*d))^j ∧
      ∀ P : Finset (Fin K), P.card = j*t → Nonempty (Stage (Fin K) V P j) := by
  induction j with
  | zero =>
    refine ⟨Unit, inferInstance, by simp, fun P hp => ?_⟩
    have pe : P = ∅ := Finset.card_eq_zero.mp (by simpa using hp)
    subst P
    exact ⟨fun _ _ => 0, by simp, fun _ _ => ⟨0,hK⟩, by simp,
      fun _ _ h => False.elim (h (Subsingleton.elim ..)),
      fun _ _ h => False.elim (h (Subsingleton.elim ..)),
      fun _ _ _ h => False.elim (h (Subsingleton.elim ..))⟩
  | succ j ih =>
    obtain ⟨V,inst,vsize,hv⟩ := ih (by omega)
    obtain ⟨m,msize,hm⟩ := uniform K d t j
    refine ⟨Fin m × V, inferInstance, ?_, ?_⟩
    · rw [Nat.factorial_succ, mul_pow, card_prod, card_fin]
      refine (Nat.mul_le_mul msize vsize).trans_eq ?_
      rw [pow_succ _ j]
      ac_rfl
    · intro P hp
      obtain ⟨S,hs,hfar⟩ := hm P hp
      have hrest (i : Fin m) : (P \ S i).card = j*t := by
        rw [Finset.card_sdiff_of_subset (hs i).1,hp,(hs i).2,Nat.succ_mul]
        omega
      exact prepend game (by omega) S (fun i => (hs i).1) hfar
        (fun i => Classical.choice (hv _ (hrest i)))

/-- An explicit finite assertion about all triples of different vertices.
The value of the edge function on the diagonal has no mathematical role. -/
def Avoids (K n : ℕ) : Prop :=
  ∃ f : Fin n → Fin n → Fin K, (∀ a b, f a b = f b a) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b = f a c → f a b = f b c → False

/-- Only the existence of the two rules at (d,s) is assumed.
The conclusion includes an integer size bound and a triangle-free colouring. -/
theorem finite_ramsey (game : Cover d s) (hK : 0 < K) (budget : s*t ≤ K) :
    ∃ n : ℕ, s.factorial^t ≤ n * (K+1)^(2*d*s) ∧ Avoids K n := by
  obtain ⟨V,inst,hsize,hstage⟩ := stages game hK s (le_refl _) t
  let e : Fin (s*t) ↪ Fin K := Fin.castLEEmb budget
  let P := Finset.univ.image e
  have hp : P.card = s*t := by
    rw [show P = _ from rfl,Finset.card_image_of_injective _ e.injective,
      Finset.card_univ,card_fin]
  obtain ⟨X⟩ := hstage P hp
  let g := (Fintype.equivFin V).symm
  refine ⟨card V, by rwa [pow_mul _ (2*d)], fun a b => X.col (g a) (g b),
    fun _ _ => X.sym _ _, ?_⟩
  intro a b c ab ac bc
  exact X.triangle _ _ _ (g.injective.ne ab) (g.injective.ne ac) (g.injective.ne bc)

end Adaptive
