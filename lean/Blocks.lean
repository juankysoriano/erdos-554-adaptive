import Cover

/-!
Prepend one palette class to every old history. A new triangle would
be internal, meet two blocks or meet three. For two blocks we use the
cover. For three blocks one colour would separate all three pairs.
-/

namespace Adaptive

variable {C V I : Type} [DecidableEq C] [LinearOrder I]
variable {P : Finset C} {j d s : ℕ}

omit [DecidableEq C] in
private theorem odd (A B D : Finset C) (c : C)
    (ab : Opposite A B c) (ad : Opposite A D c) (bd : Opposite B D c) : False := by
  rcases ab with ⟨hb,ha⟩ | ⟨ha,hb⟩
  · rcases ad with ⟨hd,_⟩ | ⟨h,_⟩
    · exact bd.elim (fun h => h.2 hb) (fun h => h.2 hd)
    · exact ha h
  · rcases ad with ⟨_,h⟩ | ⟨_,hd⟩
    · exact h ha
    · exact bd.elim (fun h => hd h.1) (fun h => hb h.1)

private theorem free (f : I × V → I × V → C) (S : I → Finset C)
    (X : ∀ i, Stage C V (P \ S i) j)
    (sym : ∀ x y, f x y = f y x)
    (same : ∀ i x y, f (i,x) (i,y) = (X i).col x y)
    (cross : ∀ i l x y, i ≠ l → Opposite (S i) (S l) (f (i,x) (l,y)))
    (safe : ∀ i l x y z, i ≠ l → x ≠ y →
      f (i,x) (i,y) = f (i,x) (l,z) → f (i,x) (i,y) = f (i,y) (l,z) → False)
    (u v w : I × V) (hne : u ≠ v) (hne' : u ≠ w) (hne'' : v ≠ w)
    (e : f u v = f u w) (e' : f u v = f v w) : False := by
  obtain ⟨i,x⟩ := u
  obtain ⟨l,y⟩ := v
  obtain ⟨m,z⟩ := w
  by_cases il : i = l
  · subst l
    have xy : x ≠ y := fun h => hne (by rw [h])
    by_cases im : i = m
    · subst m
      simp only [same] at e e'
      exact (X i).triangle x y z xy (fun h => hne' (by rw [h]))
        (fun h => hne'' (by rw [h])) e e'
    · exact safe i m x y z im xy e e'
  by_cases im : i = m
  · subst m
    exact safe i l x z y il (fun h => hne' (by rw [h])) e.symm
      (e.symm.trans (e'.trans (sym _ _)))
  by_cases lm : l = m
  · subst m
    exact safe l i y z x (Ne.symm il) (fun h => hne'' (by rw [h]))
      (e'.symm.trans (sym _ _)) (e'.symm.trans (e.trans (sym _ _)))
  apply odd (S i) (S l) (S m) (f (i,x) (l,y)) (cross i l x y il)
  · rw [e]
    exact cross i m x z im
  · rw [e']
    exact cross l m y z lm

theorem prepend (game : Cover d s) (hjs : j ≤ s)
    (S : I → Finset C) (sub : ∀ i, S i ⊆ P)
    (far : ∀ i l, i ≠ l → d ≤ (S i \ S l).card)
    (X : ∀ i, Stage C V (P \ S i) j) : Nonempty (Stage C (I × V) P (j+1)) := by
  classical
  have br (i l : I) (h : i ≠ l) : Nonempty (Bridge (X i) (X l)) :=
    bridge_exists game hjs (sub i) (sub l) (far l i h.symm) (far i l h) _ _
  let b (i l : I) (h : i ≠ l) := Classical.choice (br i l h)
  let f (u v : I × V) :=
    if h : u.1 = v.1 then (X u.1).col u.2 v.2
    else if u.1 < v.1 then (b u.1 v.1 h).edge u.2 v.2
    else (b v.1 u.1 (Ne.symm h)).edge v.2 u.2
  have same (i : I) (x y : V) : f (i,x) (i,y) = (X i).col x y := by simp [f]
  have sym (x y : I × V) : f x y = f y x := by
    obtain ⟨i,x⟩ := x
    obtain ⟨l,y⟩ := y
    rcases lt_trichotomy i l with h | h | h
    · simp [f,h, h.ne, h.ne', h.not_gt]
    · subst l
      rw [same, same, (X i).sym]
    · simp [f,h, h.ne, h.ne', h.not_gt]
  have oriented (i l : I) (h : i ≠ l) :
      ∃ g : Bridge (X i) (X l), ∀ x y, f (i,x) (l,y) = g.edge x y := by
    by_cases lt : i < l
    · exact ⟨b i l h, by intro x y; simp [f, h, lt]⟩
    · exact ⟨(b l i h.symm).flip, by intro x y; simp [f, h, lt, Bridge.flip]⟩
  have cross (i l : I) (x y : V) (h : i ≠ l) : Opposite (S i) (S l) (f (i,x) (l,y)) := by
    obtain ⟨g,hg⟩ := oriented i l h
    rw [hg]
    exact g.crosses x y
  let time (u : I × V) (c : C) := if c ∈ S u.1 then 0 else (X u.1).time u.2 c + 1
  refine ⟨time, ?_, f, sym, ?_, ?_, free f S X sym same cross ?_⟩
  · intro u c hc
    by_cases h : c ∈ S u.1
    · simp [time,h]
    · simpa [time,h] using (X u.1).bound u.2 c (Finset.mem_sdiff.mpr ⟨hc,h⟩)
  · rintro ⟨i,x⟩ ⟨l,y⟩ h
    by_cases il : i = l
    · subst l
      rw [same]
      exact (Finset.mem_sdiff.mp ((X i).palette x y (fun he => h (by rw [he])))).1
    · exact (cross i l x y il).elim (fun z => sub l z.1) (fun z => sub i z.1)
  · rintro ⟨i,x⟩ ⟨l,y⟩ h
    by_cases il : i = l
    · subst l
      have ne : x ≠ y := fun he => h (by rw [he])
      have out := (Finset.mem_sdiff.mp ((X i).palette x y ne)).2
      have hs := (X i).splits x y ne
      rw [same]
      refine ⟨by simpa [time, out] using hs.1, ?_⟩
      intro c hc
      by_cases mem : c ∈ S i
      · simp [time,mem]
      · simp only [time, ite_eq_right mem, ite_eq_right out, lt_min_iff, Nat.add_lt_add_iff_right] at hc
        have eq := hs.2 c (by simpa only [lt_min_iff] using hc)
        simp [time,mem,eq]
    · rcases cross i l x y il with ⟨hm,hn⟩ | ⟨hm,hn⟩ <;>
        simp [Split, Agree, time, hm, hn]
  · intro i l x y z h ne e e'
    obtain ⟨g,hg⟩ := oriented i l h
    rw [same,hg] at e e'
    exact g.safeL x y z ne e e'

end Adaptive
