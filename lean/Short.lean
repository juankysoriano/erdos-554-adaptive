import Lift

/-! A short list of readable events. Labels cannot repeat within a
    record. Different records may schedule the same label at different
    times. We produce one hit per listed record with no conflict. -/

namespace Adaptive.Short
open Finset
variable {I L : Type} [DecidableEq I] [DecidableEq L] {m : ℕ}

abbrev Event (L : Type) := ℕ × L

structure Selection (S : Finset I) (F : Finset L) (word : I → Fin m → Event L) where
  pick : I → Event L
  valid : ∀ i ∈ S, (∃ a, word i a = pick i) ∧ (pick i).2 ∉ F
  safe : ∀ i ∈ S, ∀ j ∈ S, (pick i).2 = (pick j).2 →
    (∀ a, min (word i a).1 (word j a).1 < min (pick i).1 (pick j).1 →
      word i a = word j a) → pick i = pick j

private def group (S : Finset I) (first : I → Event L) (e : Event L) :=
  S.filter fun i => first i = e

private theorem heavy (S : Finset I) (first : I → Event L) (k : ℕ)
    (few : S.card < 2^(k+1)) (e f : Event L)
    (he : 2^k ≤ (group S first e).card) (hf : 2^k ≤ (group S first f).card) :
    e = f := by
  by_contra ne
  have hd : Disjoint (group S first e) (group S first f) := by
    refine disjoint_left.mpr fun i hi hj => ne ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hu : group S first e ∪ group S first f ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd] at hc
  rw [pow_succ] at few
  omega

/-- At every first symbol either it is predicted or there is a
    continuation. The same forbidden set is used on all continuations,
    except for removing the actual first label, which cannot recur. -/
private theorem action (S : Finset I) (first : I → Event L) (F : Finset L)
    (k m : ℕ) (few : S.card < 2^(k+1)) (room : 2*(k+1)+F.card ≤ m+1) :
    ∃ (hit : Event L → Prop) (spent : Finset L),
      (∀ e, hit e → e.2 ∉ F ∧ e.2 ∈ spent) ∧
      (∀ e f, hit e → hit f → e = f) ∧ F ⊆ spent ∧
      ∀ e, ¬hit e → ∃ k' : ℕ, (group S first e).card < 2^k' ∧
        2*k'+(spent.erase e.2).card ≤ m := by
  by_cases h : ∃ e, 2^k ≤ (group S first e).card ∧ e.2 ∉ F
  · obtain ⟨e,he,hf⟩ := h
    refine ⟨(· = e),insert e.2 F,?_,?_,subset_insert _ _,?_⟩
    · rintro a rfl
      exact ⟨hf,mem_insert_self _ _⟩
    · exact fun a b ha hb => ha.trans hb.symm
    intro f hne
    refine ⟨k,lt_of_not_ge (fun hh => hne (heavy S first k few f e hh he)),?_⟩
    have hc := card_le_card (erase_subset f.2 (insert e.2 F))
    rw [card_insert_of_notMem hf] at hc
    omega
  · refine ⟨fun _ => False,F,fun _ a => a.elim,fun _ _ a => a.elim,Subset.rfl,?_⟩
    intro e _
    by_cases small : (group S first e).card < 2^k
    · refine ⟨k,small,?_⟩
      have := card_le_card (erase_subset e.2 F)
      omega
    · have hmem : e.2 ∈ F := by
        by_contra hm
        exact h ⟨e,le_of_not_gt small,hm⟩
      refine ⟨k+1,lt_of_le_of_lt (card_le_card (filter_subset _ _)) few,?_⟩
      have := card_erase_lt_of_mem hmem
      omega

variable [Nonempty L]

omit [DecidableEq I] [DecidableEq L] in
private theorem vacant (S : Finset I) (F : Finset L) (word : I → Fin m → Event L)
    (tiny : S.card < 2^0) : Nonempty (Selection S F word) := by
  have he : S = ∅ := card_eq_zero.mp (by simpa using tiny)
  subst S
  exact ⟨⟨fun _ => Classical.arbitrary _,by simp,by simp⟩⟩

theorem select (S : Finset I) (F : Finset L) (word : I → Fin m → Event L)
    (inc : ∀ i ∈ S, StrictMono fun a => (word i a).1)
    (uniq : ∀ i ∈ S, Function.Injective fun a => (word i a).2)
    (k : ℕ) (few : S.card < 2^k) (room : 2*k+F.card ≤ m) :
    Nonempty (Selection S F word) := by
  classical
  induction m generalizing S F k with
  | zero =>
    have : k = 0 := by omega
    exact vacant _ _ _ (by rwa [this] at few)
  | succ m ih =>
    cases k with
    | zero => exact vacant _ _ _ few
    | succ k =>
      let first (i : I) := word i 0
      let tail (i : I) (a : Fin m) := word i a.succ
      obtain ⟨hit,G,hg,one,fg,sub⟩ := action S first F k m few room
      have child (e) (hn : ¬hit e) :
          Nonempty (Selection (group S first e) (G.erase e.2) tail) := by
        obtain ⟨l,hl,hr⟩ := sub e hn
        refine ih _ _ _ ?_ ?_ l hl hr
        · intro i hi a b h
          exact inc i (mem_filter.mp hi).1 (Fin.succ_lt_succ_iff.mpr h)
        · intro i hi a b h
          exact Fin.succ_injective _ (uniq i (mem_filter.mp hi).1 h)
      let next (e) (hn : ¬hit e) := Classical.choice (child e hn)
      let p (i : I) := if h : hit (first i) then first i else (next (first i) h).pick i
      have aux (i : I) (hi : i ∈ S) (hn : ¬ hit (first i)) :
          (∃ a : Fin m, tail i a = p i) ∧ (p i).2 ∉ G := by
        have hx := (next (first i) hn).valid i (mem_filter.mpr ⟨hi,rfl⟩)
        rw [show p i = _ from dite_eq_right hn]
        obtain ⟨⟨a,ha⟩,hne⟩ := hx
        refine ⟨⟨a,ha⟩,fun h => hne (mem_erase.mpr ⟨?_,h⟩)⟩
        rw [← ha]
        exact fun eq => (Fin.succ_ne_zero a) (uniq i hi eq)
      refine ⟨⟨p,?_,?_⟩⟩
      · intro i hi
        by_cases h : hit (first i)
        · simp only [p, dite_eq_left h]
          exact ⟨⟨0,rfl⟩,(hg _ h).1⟩
        obtain ⟨⟨a,ha⟩,hf⟩ := aux i hi h
        exact ⟨⟨a.succ,ha⟩, fun hmem => hf (fg hmem)⟩
      intro i hi j hj eq same
      by_cases hx : hit (first i)
      · by_cases hy : hit (first j)
        · simp only [p,dite_eq_left hx,dite_eq_left hy]
          exact one _ _ hx hy
        have hmem : (p i).2 ∈ G := by
          simp only [p,dite_eq_left hx]
          exact (hg _ hx).2
        exact ((aux _ hj hy).2 (eq ▸ hmem)).elim
      by_cases hy : hit (first j)
      · have hmem : (p j).2 ∈ G := by
          simp only [p,dite_eq_left hy]
          exact (hg _ hy).2
        exact ((aux _ hi hx).2 (eq.symm ▸ hmem)).elim
      obtain ⟨a,ha⟩ := (aux _ hi hx).1
      obtain ⟨b,hb⟩ := (aux _ hj hy).1
      have ea : (word i 0).1 < (p i).1 := by
        rw [← ha]
        exact inc i hi (Fin.succ_pos a)
      have eb : (word j 0).1 < (p j).1 := by
        rw [← hb]
        exact inc j hj (Fin.succ_pos b)
      have e : first i = first j := same 0 (lt_min
        (lt_of_le_of_lt (min_le_left _ _) ea)
        (lt_of_le_of_lt (min_le_right _ _) eb))
      let g := next (first j) hy
      have e1 : p i = g.pick i := by
        simp only [p,dite_eq_right hx]
        have congr : ∀ a b (ha : ¬hit a) (hb : ¬hit b), a=b →
            (next a ha).pick i = (next b hb).pick i := by
          rintro a _ ha hb rfl
          rfl
        exact congr _ _ hx hy e
      have e2 : p j = g.pick j := by simp only [p,dite_eq_right hy]; rfl
      rw [e1,e2]
      apply g.safe i (mem_filter.mpr ⟨hi,e⟩) j (mem_filter.mpr ⟨hj,rfl⟩)
      · rwa [← e1,← e2]
      · intro l hl
        rw [← e1,← e2] at hl
        exact same l.succ hl


/-- The selected hits can be used by a causal rule. The input indexed
    by i can stand for many streams with the same readable events. -/
theorem implement {d : ℕ} [Nonempty (Fin d)]
    (S : Finset I) (word : I → Fin m → Event (Fin d))
    (inc : ∀ i ∈ S, StrictMono fun a => (word i a).1)
    (uniq : ∀ i ∈ S, Function.Injective fun a => (word i a).2)
    (k : ℕ) (few : S.card < 2^k) (room : 2*k ≤ m)
    (reads : I → Stream d → Prop)
    (real : ∀ i ∈ S, ∀ x, reads i x → ∀ a, x (word i a).2 = (word i a).1)
    (seen : ∀ i ∈ S, ∀ j ∈ S, ∀ x y, reads i x → reads j y →
      ∀ t, Agree x y t → ∀ a, min (word i a).1 (word j a).1 < t → word i a = word j a) :
    ∃ P : Plan d, (∀ x p, P.mark x p → ∃ i ∈ S, ∃ a, p = (word i a).2) ∧
      ∀ i ∈ S, ∀ x, reads i x → P.covers x := by
  obtain ⟨sel⟩ := select S ∅ word inc uniq k few (by simpa using room)
  let mark : Stream d → Fin d → Prop := fun x p =>
    ∃ i ∈ S, reads i x ∧ p = (sel.pick i).2
  have whenHit (i) (hi : i ∈ S) (x) (hx : reads i x) :
      x (sel.pick i).2 = (sel.pick i).1 := by
    obtain ⟨a,ha⟩ := (sel.valid i hi).1
    rw [← ha]
    exact real i hi x hx a
  have safe : ∀ {x y : Stream d} {p}, mark x p → mark y p → Split x y p → False := by
    rintro x y p ⟨i,hi,hx,ei⟩ ⟨j,hj,hy,ej⟩ ⟨hne,hag⟩
    have xi : x p = (sel.pick i).1 := by rw [ei, whenHit i hi x hx]
    have yj : y p = (sel.pick j).1 := by rw [ej, whenHit j hj y hy]
    rw [xi,yj] at hag
    have h := sel.safe i hi j hj (ei.symm.trans ej) (seen i hi j hj x y hx hy _ hag)
    exact hne (xi.trans ((congrArg Prod.fst h).trans yj.symm))
  refine ⟨⟨mark,@safe⟩,?_,?_⟩
  · rintro x p ⟨i,hi,_,rfl⟩
    obtain ⟨a,ha⟩ := (sel.valid i hi).1
    exact ⟨i,hi,a,congrArg Prod.snd ha.symm⟩
  · intro i hi x hx
    exact ⟨(sel.pick i).2,i,hi,hx,rfl⟩

end Adaptive.Short
