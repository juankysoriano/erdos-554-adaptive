import Reserve

/-! A finite theorem for the family of masks in Note I, Lemma 6.
Slots that are too large are replaced with a pair of empty sets.
Repeated slots do not affect the conclusion. -/

namespace Adaptive.Reserve
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {L U d m : ℕ}

private def listed (u : Fin L → Option I) : Finset I :=
  univ.filter (fun x => ∃ a, u a = some x)

private theorem list_length (u : Fin L → Option I) : (listed u).card ≤ L := by
  have sub : Set.MapsTo some (listed u) (↑(univ.image u) : Set (Option I)) := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have h := (card_le_card_of_injOn some sub (fun _ _ _ _ hx => Option.some.inj hx)).trans
    card_image_le
  simpa only [card_univ,Fintype.card_fin] using h

private theorem list_encode (R : Finset I) (h : R.card ≤ L) :
    ∃ u : Fin L → Option I, listed u = R := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥R ≤ Fintype.card (Fin L) by
      rwa [Fintype.card_coe,Fintype.card_fin])
  let u (i : Fin L) := if hi : ∃ a, e a = i then some hi.choose.val else none
  refine ⟨u,?_⟩
  ext x
  simp only [listed,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold u at hi
    split at hi
    next hx =>
      rw [← Option.some.inj hi]
      exact hx.choose.property
    next => contradiction
  · intro hx
    let a : ↥R := ⟨x,hx⟩
    have he : ∃ b, e b = e a := ⟨a,rfl⟩
    refine ⟨e a,?_⟩
    simp only [u,dite_eq_left he,e.injective he.choose_spec]
    rfl

private theorem amplify {a b : ℕ} (size : 0 < b) (room : a < 2 ^ m) :
    a * (b/2)^m < b^m := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^m))
  calc
    _ = a * (2 * (b/2))^m := by rw [mul_pow]; ac_rfl
    _ ≤ a * b^m := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : 2 * (b/2) ≤ b) m)
    _ < _ := Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos size)

structure Pair (d : ℕ) where
  H : Finset (Fin d)
  S : Finset (Fin d)
  separate : Disjoint H S
  small : 4*(H.card+S.card) ≤ d

private def reserve (f : Draw d) : Pair d :=
  if h : 4 * (marked {0,1} f).card ≤ d then
    ⟨marked {0} f,marked {1} f,(marked_pair f).1,by rwa [← (marked_pair f).2]⟩
  else ⟨∅,∅,by simp,by simp⟩

/-- Finite Lemma 6. Set m = j³, use the expansion from Lemma 5 and
the K distinct labels of each signal. Only the displayed finite
integer inequalities, including the list count, need to be checked. -/
theorem lemma_six (W : I → Finset (Fin d)) (G : J → Finset (Fin d))
    (hd : 16 ≤ d) (hw : Expands W L) (hg : ∀ i, 320 * U ≤ (G i).card)
    (room : (Fintype.card I+1)^L * (Fintype.card J+1)^U < 2^m) :
    ∃ P : Fin m → Pair d, ∀ R : Finset I, R.card ≤ L → ∀ T : Finset J, T.card ≤ U →
      ∃ i, Represents R W (P i).H ∧ Represents T G (P i).S := by
  let Y := (Fin L → Option I) × (Fin U → Option J)
  let b := Fintype.card (Draw d)
  let fail (y : Y) (_ : Fin m) := bad W G L U (listed y.1) (listed y.2)
  have short (y : Y) (i : Fin m) : (fail y i).card ≤ b / 2 :=
    half_bad hd hw hg _ _ (list_length _) (list_length _)
  have budget : Fintype.card Y * Fintype.card Unit * (b/2)^Fintype.card (Fin m) <
      Fintype.card (Draw d) ^ Fintype.card (Fin m) := by
    simp only [Y,Fintype.card_prod,Fintype.card_unit,mul_one,Fintype.card_pi_const,
      Fintype.card_option,Fintype.card_fin]
    simpa only [b,Draw,Fintype.card_pi_const,Fintype.card_fin] using
      amplify (b := Fintype.card (Draw d)) Fintype.card_pos room
  obtain ⟨F,good⟩ := Tables.avoid fail (fun (_ : Unit) (i : Fin m) => i) short budget
  refine ⟨fun i => reserve (F i),fun R hr T ht => ?_⟩
  obtain ⟨u,hu⟩ := list_encode R hr
  obtain ⟨v,hv⟩ := list_encode T ht
  obtain ⟨i,hi⟩ := good (u,v) () Function.injective_id
  have ok : F i ∉ bad W G L U R T := by simpa only [fail,hu,hv] using hi
  obtain ⟨_,small,win⟩ := after_draw hr ht ok
  rw [← (marked_pair (F i)).2] at small
  refine ⟨i,?_⟩
  simpa only [reserve,dite_eq_left small] using win

end
end Adaptive.Reserve
