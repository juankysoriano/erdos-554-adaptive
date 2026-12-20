import Lift
import Masked

/-!
Run three tests in parallel on a fixed partition. The representative
hypothesis for simultaneous arrivals is the small-list consequence of
Hall's theorem. Two ordered tests use the word-to-stream construction.
-/

namespace Adaptive

open Fintype Records Masked
variable {d j L n m r b a p : ℕ} {H U : Type}

def Plan.onSet (P : Plan d) (A : Set (Fin d)) := ∀ x i, P.mark x i → i ∈ A

def Plan.fixed (A : Set (Fin d)) (f : Fin d → ℕ) : Plan d where
  mark x p := p ∈ A ∧ x p = f p
  safe u v s := s.1 (u.2.trans v.2.symm)

def Plan.join (P Q : Plan d)
    (h : ∀ x y i, P.mark x i → Q.mark y i → False) : Plan d where
  mark x i := P.mark x i ∨ Q.mark x i
  safe := by
    rintro x y i (hx|hx) (hy|hy) hs
    · exact P.safe hx hy hs
    · exact h x y i hx hy
    · exact h y x i hy hx
    · exact Q.safe hx hy hs

theorem Plan.join_covered {P Q : Plan d} {x : Stream d}
    {h : ∀ x y i, P.mark x i → Q.mark y i → False}
    (cov : P.covers x ∨ Q.covers x) : (P.join Q h).covers x := by
  rcases cov with ⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨i,.inl hi⟩
  · exact ⟨i,.inr hi⟩

abbrev Entry (H : Type) (n m j : ℕ) := H ⊕ Seq n j ⊕ Seq m j

/-- A fixed partition of the labels and its simultaneous witnesses. -/
structure Reading (H : Type) (d j L n m r : ℕ) where
  area : Set (Fin d)
  stamp : H → Fin j
  witness : H → Set (Fin d)
  reps : ∀ T : Finset H, T.card < L → ∃ f : H → Fin d,
    Set.InjOn f T ∧ ∀ h ∈ T, f h ∈ witness h
  four : Groups n r d
  many : Groups m 1 d
  disj₁ : ∀ i, i ∈ area → i ∉ four.labels
  disj₂ : ∀ i, i ∈ area → i ∉ many.labels
  disj₃ : ∀ i, i ∈ four.labels → i ∉ many.labels

namespace Reading

variable (R : Reading H d j L n m r)

def simultaneous (x : Stream d) (h : H) :=
  R.witness h ⊆ R.area ∧ ∀ i ∈ R.witness h, x i = (R.stamp h).val

def accepts (x : Stream d) : Entry H n m j → Prop
  | .inl h => R.simultaneous x h
  | .inr (.inl w) => R.four.Reads x w
  | .inr (.inr w) => R.many.Reads x w

theorem short (T : Finset H) (hT : T.card < L) :
    ∃ P : Plan d, P.onSet R.area ∧ ∀ x h, h ∈ T → R.simultaneous x h → P.covers x := by
  obtain ⟨f,inj,hf⟩ := R.reps T hT
  let mark : Stream d → Fin d → Prop := fun x i =>
    ∃ h ∈ T, R.simultaneous x h ∧ f h = i
  have safe : ∀ {x y : Stream d} {p}, mark x p → mark y p → Split x y p → False := by
    rintro x y i ⟨h,hh,ax,rfl⟩ ⟨k,hk,ay,e⟩ split
    obtain rfl : k = h := inj hk hh e
    exact split.1 ((ax.2 _ (hf k hk)).trans (ay.2 _ (hf k hk)).symm)
  refine ⟨⟨mark,@safe⟩, ?_, ?_⟩
  · rintro x i ⟨h,hh,ax,rfl⟩
    exact ax.1 (hf h hh)
  · exact fun _ h hh ax => ⟨f h,h,hh,ax,rfl⟩

theorem parallel [Fintype H] [DecidableEq H] (survive : Entry H n m j → Prop)
    [DecidablePred survive]
    (few : (Finset.univ.filter fun h => survive (.inl h)).card < L)
    (medium : CanHit r n {w | survive (.inr (.inl w))})
    (sparse : CanHit 1 m {w | survive (.inr (.inr w))}) :
    ∃ P : Plan d, ∀ x h, R.accepts x h → survive h → P.covers x := by
  obtain ⟨P,hP,cP⟩ := R.short _ few
  obtain ⟨Q,hQ,cQ⟩ := R.four.implement medium
  obtain ⟨W,hW,cW⟩ := R.many.implement sparse
  have sep : ∀ x y i, P.mark x i → Q.mark y i → False :=
    fun x y i u v => R.disj₁ i (hP x i u) (hQ y i v)
  have both : ∀ x y i, (P.join Q sep).mark x i → W.mark y i → False := by
    rintro x y i (u|u) v
    · exact R.disj₂ i (hP x i u) (hW y i v)
    · exact R.disj₃ i (hQ x i u) (hW y i v)
  refine ⟨(P.join Q sep).join W both, ?_⟩
  rintro x (h|h|h) ok live
  · exact Plan.join_covered (.inl (Plan.join_covered
      (.inl (cP x h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩) ok))))
  · exact Plan.join_covered (.inl (Plan.join_covered (.inr (cQ x h live ok))))
  · exact Plan.join_covered (.inr (cW x h live ok))

end Reading

def asStream (w : Word d j) : Stream d := fun i => (w i).val

theorem words_count : card (Word d j) = j^d := by rw [card_pi_const,card_fin]

/-- Jointly sufficient finite inequalities for the three random tables. -/
structure Budget (d j L n m r b a p : ℕ) : Prop where
  times : 1 < j
  size : ((a : ℝ)+3)*j*Real.log j ≤ b
  positive : 1 ≤ r
  short : d+p*L < a*L
  medium : d+2*((r+1)^n-1) < a*((r+1)^n)
  sparse : d+2*((1+1)^m-1) < a*((1+1)^m)

/-- The same word table works with every reading of a fixed shape.
    The masks available to the first player are hidden from the second. -/
theorem record_table [Fintype H] [DecidableEq H] [Fintype U]
    (limit : Budget d j L n m r b a p)
    (hu : card U ≤ j^3) (hh : card H ≤ j^p)
    (E : Word d j → U → (Fin b ↪ Fin d)) :
    ∃ F : Entry H n m j → Word d j,
      ∀ (y : Word d j) (R : Reading H d j L n m r),
        ∃ P : Plan d, ∀ x h, R.accepts x h → F h ∈ bad E id y → P.covers x := by
  classical
  have hw : card (Word d j) ≤ j^d := words_count.le
  obtain ⟨f,hf⟩ := heavy E id limit.times limit.size hu hw hh limit.short
  obtain ⟨g,hg⟩ := ordered E id limit.times limit.size hu hw limit.positive limit.medium
  obtain ⟨k,hk⟩ := ordered E id limit.times limit.size hu hw (le_refl 1) limit.sparse
  let F : Entry H n m j → Word d j := Sum.elim f (Sum.elim g k)
  exact ⟨F,fun y R => R.parallel (fun h => F h ∈ bad E id y) (hf y) (hg y) (hk y)⟩

end Adaptive
