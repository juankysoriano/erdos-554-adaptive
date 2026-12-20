import Margins
import Allocation

/-! The two lists have to work on the same pair of reserved sets.
We count the colourings that fail one of the Hall tests, leave too
few choices for one signal, or exceed the total reservation budget. -/
namespace Adaptive.Reserve
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} {L U d : ℕ}
    {W : I → Finset (Fin d)} {G : J → Finset (Fin d)}

/-- Expansion required of the indexed witness sets in Lemma 5. -/
def Expands (W : I → Finset (Fin d)) (L : ℕ) : Prop :=
  ∀ A : Finset I, 1 ≤ A.card → A.card ≤ L →
    4096 * (A.card : ℝ) * (1 + Real.log ((L:ℝ)/A.card)) ≤ (A.biUnion W).card

def shortfall (W : I → Finset (Fin d)) (R : Finset I) (l : ℕ) : Finset (Draw d) :=
  (R.powersetCard l).biUnion fun A => misses (A.biUnion W) 0 l

def witnessBad (W : I → Finset (Fin d)) (R : Finset I) (L : ℕ) : Finset (Draw d) :=
  (Icc 1 L).biUnion (shortfall W R)

def signalBad (G : J → Finset (Fin d)) (T : Finset J) (U : ℕ) : Finset (Draw d) :=
  T.biUnion fun i => misses (G i) 1 U

def bad (W : I → Finset (Fin d)) (G : J → Finset (Fin d))
    (L U : ℕ) (R : Finset I) (T : Finset J) : Finset (Draw d) :=
  tooBig d ∪ witnessBad W R L ∪ signalBad G T U

private theorem union_bound {A B : Type} [DecidableEq B] (R : Finset A) (f : A → Finset B)
    (b : A → ℝ) (each : ∀ i ∈ R, ((f i).card : ℝ) ≤ b i) :
    ((R.biUnion f).card : ℝ) ≤ ∑ i ∈ R, b i := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := R) (t := f))
  rw [Nat.cast_sum] at h
  exact h.trans (sum_le_sum each)

private theorem subset_bound {l : ℕ} (h : Expands W L) (R : Finset I)
    (hr : R.card ≤ L) (hl : 1 ≤ l) (hu : l ≤ L) :
    ((shortfall W R l).card : ℝ) ≤
      (Fintype.card (Draw d) : ℝ) * ((1:ℝ)/16)^l := by
  let v := ⌈4096 * (l:ℝ) * (1 + Real.log ((L:ℝ)/l))⌉₊
  let p := (Fintype.card (Draw d) : ℝ)
  let f (A : Finset I) := misses (A.biUnion W) 0 l
  have each : ∀ A ∈ R.powersetCard l, ((f A).card : ℝ) ≤ p * cost l v := by
    intro A ha
    have hc := (mem_powersetCard.mp ha).2
    have minSize : v ≤ (A.biUnion W).card := by
      apply Nat.ceil_le.mpr
      simpa only [hc] using h A (by omega) (by omega)
    refine (misses_bound (A.biUnion W) 0 l).trans ?_
    unfold cost
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) minSize)
      (by positivity)) (by positivity)
  have many := union_bound (R.powersetCard l) f (fun _ => p * cost l v) each
  rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_left_comm] at many
  refine many.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have more := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose l hr)
  exact (mul_le_mul_of_nonneg_right more (cost_nonneg l v)).trans
    (witness_cost hl hu (Nat.le_ceil _))

theorem witness_bound (h : Expands W L) (R : Finset I) (hr : R.card ≤ L) :
    8 * ((witnessBad W R L).card : ℝ) ≤ Fintype.card (Draw d) := by
  have many := union_bound (Icc 1 L) (shortfall W R)
    (fun l => (Fintype.card (Draw d) : ℝ) * ((1:ℝ)/16)^l)
    (fun l hl => subset_bound h R hr (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
  rw [← mul_sum] at many
  refine (mul_le_mul_of_nonneg_left many (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (witness_budget L)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Draw d)))).trans_eq (mul_one _)

theorem signal_bound (G : J → Finset (Fin d)) (T : Finset J) (ht : T.card ≤ U)
    (hg : ∀ i, 320 * U ≤ (G i).card) :
    8 * ((signalBad G T U).card : ℝ) ≤ Fintype.card (Draw d) := by
  let p := (Fintype.card (Draw d) : ℝ)
  have each (i : J) : ((misses (G i) 1 U).card : ℝ) ≤ p * cost U (320*U) := by
    refine (misses_bound (G i) 1 U).trans ?_
    unfold cost
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg i))
      (by positivity)) (by positivity)
  have many := union_bound T (fun i => misses (G i) 1 U)
    (fun _ => p * cost U (320*U)) (fun i _ => each i)
  rw [sum_const,nsmul_eq_mul,mul_left_comm] at many
  refine (mul_le_mul_of_nonneg_left many (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [mul_left_comm,← mul_assoc (8:ℝ)]
  have up : (T.card : ℝ) ≤ U := by exact_mod_cast ht
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up
    (by norm_num : (0:ℝ) ≤ 8)) (cost_nonneg U (320*U))).trans (signal_budget le_rfl)
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Draw d)))).trans_eq (mul_one _)

theorem half_bad (hd : 16 ≤ d) (hw : Expands W L) (hg : ∀ i, 320 * U ≤ (G i).card)
    (R : Finset I) (T : Finset J) (hr : R.card ≤ L) (ht : T.card ≤ U) :
    (bad W G L U R T).card ≤ Fintype.card (Draw d) / 2 := by
  have join : (bad W G L U R T).card ≤
      (tooBig d).card + (witnessBad W R L).card + (signalBad G T U).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hc := (Nat.cast_le (α := ℝ)).mpr join
  push_cast at hc
  have h : ((bad W G L U R T).card : ℝ) * 2 ≤ Fintype.card (Draw d) := by
    linarith [tooBig_bound hd,witness_bound hw R hr,signal_bound G T ht hg]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by exact_mod_cast h)

def Represents (R : Finset I) (W : I → Finset (Fin d)) (H : Finset (Fin d)) : Prop :=
  ∃ a : ↥R → Fin d, Function.Injective a ∧ ∀ i, a i ∈ W i.val ∩ H

private theorem representatives (R : Finset I) (W : I → Finset (Fin d))
    (H : Finset (Fin d)) (hall : ∀ A ⊆ R, A.card ≤ (A.biUnion W ∩ H).card) :
    Represents R W H := by
  let f (i : ↥R) := W i.val ∩ H
  apply (all_card_le_biUnion_card_iff_existsInjective' f).mp
  intro S
  have sub : S.image Subtype.val ⊆ R := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  have h := hall _ sub
  rw [card_image_of_injective _ Subtype.val_injective,image_biUnion,biUnion_inter] at h
  exact h

theorem after_draw {R : Finset I} {T : Finset J} {f : Draw d}
    (hr : R.card ≤ L) (ht : T.card ≤ U) (ok : f ∉ bad W G L U R T) :
    Disjoint (marked {0} f) (marked {1} f) ∧
    4*((marked {0} f).card + (marked {1} f).card) ≤ d ∧
    Represents R W (marked {0} f) ∧ Represents T G (marked {1} f) := by
  obtain ⟨disj,count⟩ := marked_pair f
  refine ⟨disj,?_,representatives R W _ ?_,representatives T G _ ?_⟩
  · rw [← count]
    by_contra! h
    exact ok (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,h⟩)))))
  · intro A sub
    by_contra! h
    apply ok
    apply mem_union.mpr
    left
    apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨A.card,mem_Icc.mpr
      ⟨by omega,(card_le_card sub).trans hr⟩,?_⟩
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨sub,rfl⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · intro A sub
    by_contra! h
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
    have le : (G i ∩ marked {1} f).card ≤ (A.biUnion G ∩ marked {1} f).card :=
      card_le_card (inter_subset_inter (subset_biUnion_of_mem G hi) (Subset.refl _))
    apply ok
    apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨i,sub hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact lt_of_le_of_lt le (lt_of_lt_of_le h ((card_le_card sub).trans ht))

end
end Adaptive.Reserve
