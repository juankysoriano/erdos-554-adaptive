import Reading

/-!
The finite assembly theorem. The remaining combinatorial inputs are a
preparation (witnesses, masks, signals and partitions) and numerical bounds.
The word tables, adaptation to histories and the guaranteed hit follow here.
-/

namespace Adaptive

open Fintype Masked
variable {d j L n m r b a p : ℕ} {H U : Type}

structure Preparation (H U : Type) (d j L n m r b : ℕ) where
  reserve : Fin b ↪ Fin d
  mask : U → Set (Fin d)
  regular : Word d j → Prop
  exceptionalIndex : Word d j → H
  cut : Word d j → ℕ
  reading : Word d j → Reading H d j L n m r
  readable : ∀ y z, regular y → regular z →
    Agree (asStream y) (asStream z) (cut y + 1) → reading y = reading z
  eligible : Word d j → U → (Fin b ↪ Fin d)
  fresh : ∀ y, regular y → ∀ u i, eligible y u i ∉ mask u ∧
    cut y < asStream y (eligible y u i)
  /-- The consequence of choosing representatives for the two short lists.
      The mask and their timing depend only on x and the list T. -/
  early : ∀ (x : Word d j) (T : Finset H), T.card < L →
    ∃ (u : U) (g : Fin d → Fin j), ∀ y : Word d j,
      ((¬regular y ∧ exceptionalIndex y ∈ T) ∨
       (regular y ∧ ¬∃ h, (reading y).accepts (asStream x) h)) →
      ∃ i ∈ mask u, y i = g i

namespace Preparation

variable (B : Preparation H U d j L n m r b)

private theorem post [Fintype U] (x : Word d j) (u : U) (F : Entry H n m j → Word d j) :
    ∃ Q : Plan d, (∀ y i, Q.mark y i → i ∉ B.mask u) ∧
      ∀ y, B.regular y → (∃ h, (B.reading y).accepts (asStream x) h) →
        ¬ Q.covers (asStream y) → ∃ h, (B.reading y).accepts (asStream x) h ∧
          F h ∈ bad B.eligible id y := by
  classical
  let ok (R : Reading H d j L n m r) := ∃ h, R.accepts (asStream x) h
  let pick (R) (e : ok R) := Classical.choose e
  let mark : Stream d → Fin d → Prop := fun z i =>
    ∃ y, asStream y = z ∧ B.regular y ∧ ∃ e : ok (B.reading y),
      i ∉ B.mask u ∧ B.cut y < z i ∧ z i = asStream (F (pick _ e)) i
  have safe : ∀ {s t : Stream d} {i}, mark s i → mark t i → Split s t i → False := by
    rintro s t i ⟨y,rfl,ry,ey,_,hy,gy⟩ ⟨z,rfl,rz,ez,_,hz,gz⟩ ⟨ne,agree⟩
    have eq : B.reading y = B.reading z := by
      rcases le_total (asStream y i) (asStream z i) with h|h
      · exact B.readable y z ry rz (agree.mono (le_min hy (le_trans hy h)))
      · exact (B.readable z y rz ry (agree.symm.mono (le_min (le_trans hz h) hz))).symm
    have heq : pick _ ey = pick _ ez := by
      exact (show ∀ R S, R = S → ∀ f : ok R, ∀ g : ok S, pick R f = pick S g from
        by rintro R _ rfl f g; rfl) _ _ eq ey ez
    rw [heq] at gy
    exact ne (gy.trans gz.symm)
  refine ⟨⟨mark,@safe⟩, ?_, ?_⟩
  · rintro _ _ ⟨_,_,_,_,e,_⟩
    exact e
  · intro y reg e miss
    refine ⟨pick _ e,Classical.choose_spec e,mem_bad.mpr ⟨u,?_⟩⟩
    intro i he
    obtain ⟨hi,hg⟩ := B.fresh y reg u i
    exact miss ⟨B.eligible y u i,y,rfl,reg,e,hi,hg,congrArg Fin.val he.symm⟩

private theorem fixedTable [Fintype H] [DecidableEq H]
    (limit : Budget d j L n m r b a p) (hh : card H ≤ j^p) :
    ∃ G : H → Word d j, ∀ x : Word d j, ∃ T : Finset H, T.card < L ∧
      ∀ h, h ∉ T → ∃ i : Fin b, x (B.reserve i) = G h (B.reserve i) := by
  let E := fun (_ : Word d j) (_ : Unit) => B.reserve
  have hu : card Unit ≤ j^3 := by
    rw [Fintype.card_unit]
    exact Nat.pow_pos (by have := limit.times; omega)
  obtain ⟨G,hG⟩ := heavy E id limit.times limit.size hu words_count.le hh limit.short
  refine ⟨G,fun x => ⟨_,hG x,?_⟩⟩
  intro h hm
  by_contra! hne
  exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_bad.mpr
    ⟨(),fun i => (hne i).symm⟩⟩)

private theorem words_to_cover (P Q : Word d j → Plan d)
    (win : ∀ x y, (P y).covers (asStream x) ∨ (Q x).covers (asStream y)) :
    Nonempty (Cover d j) := by
  classical
  let z := Plan.fixed (d := d) ∅ (fun _ => 0)
  let lift (f : Word d j → Plan d) (x : Stream d) :=
    if h : InRange j x then f (fun i => ⟨x i,h i⟩) else z
  apply cover_of_plans (lift P) (lift Q)
  intro x y hx hy
  simp only [lift,dite_eq_left hx,dite_eq_left hy]
  exact win (fun i => ⟨x i,hx i⟩) (fun i => ⟨y i,hy i⟩)

include B in
/-- The simultaneous witness table, masked record tables and both
    causal guessing strategies are constructed from the finite inputs. -/
theorem assemble [Fintype H] [Fintype U]
    (limit : Budget d j L n m r b a p) (hu : card U ≤ j^3) (hh : card H ≤ j^p) :
    Nonempty (Cover d j) := by
  classical
  obtain ⟨F,hF⟩ := record_table limit hu hh B.eligible
  obtain ⟨G,hG⟩ := B.fixedTable limit hh
  have left (y : Word d j) : ∃ P : Plan d,
      (B.regular y → ∀ x h, (B.reading y).accepts x h →
        F h ∈ bad B.eligible id y → P.covers x) ∧
      (¬ B.regular y → ∀ x : Word d j,
        (∃ i : Fin b, x (B.reserve i) = G (B.exceptionalIndex y) (B.reserve i)) →
          P.covers (asStream x)) := by
    by_cases reg : B.regular y
    · obtain ⟨P,hP⟩ := hF y (B.reading y)
      exact ⟨P,fun _ => hP,fun e => (e reg).elim⟩
    · refine ⟨Plan.fixed (Set.range B.reserve) (asStream (G (B.exceptionalIndex y))),
        fun e => (reg e).elim,?_⟩
      rintro _ x ⟨i,hi⟩
      exact ⟨B.reserve i,⟨i,rfl⟩,congrArg Fin.val hi⟩
  choose P hP using left
  have right (x : Word d j) : ∃ Q : Plan d, ∀ y : Word d j,
      (P y).covers (asStream x) ∨ Q.covers (asStream y) := by
    obtain ⟨T,small,exc⟩ := hG x
    obtain ⟨u,g,start⟩ := B.early x T small
    obtain ⟨Q,hQ,endgame⟩ := B.post x u F
    let A := Plan.fixed (B.mask u) (asStream g)
    have sep : ∀ s t i, A.mark s i → Q.mark t i → False :=
      fun _ t i hs ht => hQ t i ht hs.1
    refine ⟨A.join Q sep,fun y => ?_⟩
    by_cases h : (¬ B.regular y ∧ B.exceptionalIndex y ∈ T) ∨
        (B.regular y ∧ ¬∃ w, (B.reading y).accepts (asStream x) w)
    · obtain ⟨i,hi,hit⟩ := start y h
      exact .inr (Plan.join_covered (.inl ⟨i,hi,congrArg Fin.val hit⟩))
    by_cases reg : B.regular y
    · have good : ∃ w, (B.reading y).accepts (asStream x) w :=
        by_contra (fun bad => h (.inr ⟨reg,bad⟩))
      by_cases cover : Q.covers (asStream y)
      · exact .inr (Plan.join_covered (.inr cover))
      obtain ⟨w,ok,live⟩ := endgame y reg good cover
      exact .inl ((hP y).1 reg _ w ok live)
    · exact .inl ((hP y).2 reg x (exc _ (fun e => h (.inl ⟨reg,e⟩))))
  choose Q hQ using right
  exact words_to_cover P Q hQ

end Preparation
end Adaptive
