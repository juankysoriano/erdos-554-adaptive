import Allocation

/-!
Two very large arrivals. For every position, each player owns a
line of one array and requests representatives on a line of the other
array. Each player's rule depends only on the line index and exception
set on that player's own side. Different reserves are permitted.
-/

namespace Adaptive.Giant
open Finset Allocation

abbrev Cell (T : Type) (q : ℕ) := T × Fin (q+1)

variable {T A D : Type} {q B e : ℕ} {w : Fin (q+1) → ℕ}

def weight (w : Fin (q+1) → ℕ) (i : Cell T q) := w i.2

structure Budget (w : Fin (q+1) → ℕ) (B e : ℕ) : Prop where
  room : ∀ l, w l + 2*e ≤ B
  last : 2*e < w (Fin.last q)
  rise : ∀ i : Fin q, w i.succ ≤ 2*w i.castSucc

def advance (i : Cell T q) : Cell T q :=
  (i.1, Fin.lastCases (motive := fun _ => Fin (q+1)) (Fin.last q) Fin.succ i.2)

private theorem next_weight (budget : Budget w B e) (i : Cell T q) :
    weight w (advance i) ≤ 2*weight w i := by
  obtain ⟨t,l⟩ := i
  induction l using Fin.lastCases with
  | last => simp only [weight, advance, Fin.lastCases_last]; omega
  | cast i =>
    simp only [weight, advance, Fin.lastCases_castSucc]
    exact budget.rise i

private theorem image_bound {I J : Type} [DecidableEq I] [DecidableEq J]
    (S : Finset I) (f : I → J) (g : J → ℕ) :
    ∑ j ∈ S.image f, g j ≤ ∑ i ∈ S, g (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [image_insert, sum_insert hi]
    by_cases h : f i ∈ T.image f
    · rw [insert_eq_of_mem h]; omega
    rw [sum_insert h]; omega

variable [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq D]
    {W : Cell T q → Finset A} {Z : Finset A}

def bad (w : Fin (q+1) → ℕ) (W : Cell T q → Finset A) (Z : Finset A) :
    Finset (Cell T q) := univ.filter fun i => weight w i ≤ (W i ∩ Z).card

def demand (w : Fin (q+1) → ℕ) (W : Cell T q → Finset A) (Z : Finset A) :
    Finset (Cell T q) :=
  (univ.image fun t : T => (t,(0 : Fin (q+1)))) ∪ (bad w W Z).image advance

theorem error_cost (budget : Budget w B e) (sparse : Z.card ≤ e)
    (wide : Expands B (weight w) W) :
    ∑ i ∈ bad w W Z, weight w i ≤ 2*e := by
  apply le_trans (wide.bad_mass Z ?_ _ (fun i hi => (mem_filter.mp hi).2))
  · omega
  · intro i
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 sparse) _).trans (budget.room i.2)

theorem demand_cost (budget : Budget w B e) (sparse : Z.card ≤ e)
    (base : Fintype.card T * w 0 + 4*e ≤ B) (wide : Expands B (weight w) W) :
    ∑ i ∈ demand w W Z, weight w i ≤ B := by
  let R := univ.image fun t : T => (t,(0 : Fin (q+1)))
  let L := (bad w W Z).image advance
  have r : ∑ i ∈ R, weight w i ≤ Fintype.card T * w 0 := by
    refine (image_bound _ _ _).trans ?_
    simp [weight]
  have l : ∑ i ∈ L, weight w i ≤ 4*e := by
    refine (image_bound _ _ _).trans ?_
    refine (sum_le_sum (fun i _ => next_weight budget i)).trans ?_
    simp only [two_mul,sum_add_distrib]
    have h := error_cost budget sparse wide
    omega
  have h := sum_union_inter (s₁ := R) (s₂ := L) (f := weight w)
  change ∑ i ∈ R ∪ L, weight w i ≤ B
  exact (le_trans (Nat.le.intro h) (le_trans (Nat.add_le_add r l) base))

structure Plan (W : Cell T q → Finset A) (V : Cell T q → Finset D)
    (w : Fin (q+1) → ℕ) (Z : Finset A) where
  guess : T → Finset D
  once : ∀ t u x, x ∈ guess t → x ∈ guess u → t = u
  within : ∀ t x, x ∈ guess t → ∃ l, x ∈ V (t,l)
  force : ∀ t l, (t,l) ∈ demand w W Z →
    ∀ Z' : Finset D, guess t ⊆ Z' → w l ≤ (V (t,l) ∩ Z').card

variable {V : Cell T q → Finset D}

theorem line (budget : Budget w B e) (sparse : Z.card ≤ e)
    (base : Fintype.card T * w 0 + 4*e ≤ B)
    (wide : Expands B (weight w) W) (other : Expands B (weight w) V) :
    Nonempty (Plan W V w Z) := by
  obtain ⟨pick⟩ := other.picks _ (demand_cost budget sparse base wide)
  let g (t : T) := (univ : Finset (Fin (q+1))).biUnion fun l => pick.chosen (t,l)
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro t u x ht hu
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ht
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
    exact congrArg Prod.fst (pick.separate (t,a) (u,b) x ha hb)
  · intro t x hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
    exact ⟨l,pick.allowed (t,l) hl⟩
  · intro t l hd Z' hmiss
    change weight w (t,l) ≤ _
    rw [← pick.exact_size (t,l) hd]
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨pick.allowed (t,l) hx,
      hmiss (mem_biUnion.mpr ⟨l,mem_univ _,hx⟩)⟩

/-- At the true pair of arrival times, the x player's line and the
    y player's line agree on both candidate sets at every level.
    The two exception sets contain labels outside the large arrivals. -/
theorem win {U : Type} [Fintype U] [DecidableEq U]
    {W' : Cell U q → Finset A} {V' : Cell U q → Finset D}
    {Z' : Finset D} (budget : Budget w B e) (sparse : Z.card ≤ e)
    (wide : Expands B (weight w) W)
    (x : Plan W V w Z) (y : Plan V' W' w Z')
    (t : T) (u : U)
    (sameW : ∀ l, W (t,l) = W' (u,l))
    (sameV : ∀ l, V (t,l) = V' (u,l)) :
    (∃ i ∈ x.guess t, i ∉ Z') ∨ (∃ i ∈ y.guess u, i ∉ Z) := by
  by_contra! h
  have req : ∀ l, (t,l) ∈ demand w W Z ∧ (u,l) ∈ demand w V' Z' := by
    intro l
    induction l using Fin.induction with
    | zero =>
      exact ⟨mem_union_left _ (mem_image.mpr ⟨t,mem_univ t,rfl⟩),
        mem_union_left _ (mem_image.mpr ⟨u,mem_univ u,rfl⟩)⟩
    | succ i ih =>
      have hx := x.force t i.castSucc ih.1 Z' h.1
      have hy := y.force u i.castSucc ih.2 Z h.2
      rw [sameV] at hx
      rw [← sameW] at hy
      constructor
      · exact mem_union_right _ (mem_image.mpr ⟨(t,i.castSucc),
          mem_filter.mpr ⟨mem_univ _,hy⟩, by simp only [advance,Fin.lastCases_castSucc]⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(u,i.castSucc),
          mem_filter.mpr ⟨mem_univ _,hx⟩, by simp only [advance,Fin.lastCases_castSucc]⟩)
  have last := y.force u (Fin.last q) (req _).2 Z h.2
  rw [← sameW] at last
  have mark : (t,Fin.last q) ∈ bad w W Z :=
    mem_filter.mpr ⟨mem_univ _,last⟩
  have impossible := (single_le_sum (f := weight w)
    (fun _ _ => Nat.zero_le _) mark).trans (error_cost budget sparse wide)
  exact (not_le_of_gt budget.last) impossible

end Adaptive.Giant
