import Cover
import Records

/-!
A separation test for implementing record predictions as causal rules.
A certificate only needs to name intended hits. The construction extends
them to rules obeying causality and nonrepetition on every history.
-/

namespace Adaptive

variable {d j m r : ℕ} {C : Type} {x y z : C → ℕ} {t u : ℕ}

theorem Agree.symm (h : Agree x y t) : Agree y x t :=
  fun i a => (h i a.symm).symm

theorem Agree.mono (h : Agree x y t) (b : u ≤ t) : Agree x y u :=
  fun i a => h i (a.imp (fun g => lt_of_lt_of_le g b) (fun g => lt_of_lt_of_le g b))

theorem Agree.trans (h : Agree x y t) (k : Agree y z t) : Agree x z t := by
  intro i hi
  rcases hi with a|a
  · have w := h i (.inl a)
    exact w.trans (k i (.inl (w ▸ a)))
  · have w := k i (.inr a)
    exact (h i (.inr (w.symm ▸ a))).trans w

/-- Each intended hit on a given label excludes conflicting histories. -/
structure Plan (d : ℕ) where
  mark : Stream d → Fin d → Prop
  safe : ∀ {x y : Stream d} {p}, mark x p → mark y p → Split x y p → False

def Plan.covers (P : Plan d) (x : Stream d) := ∃ i, P.mark x i

def extend (P : Stream d → Plan d) : Rule d where
  guess z x t i := ∃ y, (P z).mark y i ∧ y i = t ∧ Agree y x t
  causal _ _ _ _ h _ g := by
    obtain ⟨y,a,b,c⟩ := g
    exact ⟨y,a,b,c.trans h⟩
  once z x i t u h₁ h₂ := by
    obtain ⟨y,a,rfl,c⟩ := h₁
    obtain ⟨w,b,rfl,e⟩ := h₂
    exact by_contra fun neq => (P z).safe a b
      ⟨neq,(c.mono (min_le_left _ _)).trans (e.symm.mono (min_le_right _ _))⟩

theorem extend_hits {P : Stream d → Plan d} {a x : Stream d} (h : (P a).covers x) :
    ∃ i, (extend P).hits a x i := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,x,hi,rfl,fun _ _ => rfl⟩

theorem cover_of_plans (P Q : Stream d → Plan d)
    (win : ∀ x y, InRange j x → InRange j y → (P y).covers x ∨ (Q x).covers y) :
    Nonempty (Cover d j) :=
  ⟨⟨extend P, extend Q, fun x y a b => (win x y a b).imp extend_hits extend_hits⟩⟩

open Records

abbrev Seq (m j : ℕ) := Fin m → Fin j

/-- Extract a predictor indexed by whole words but using only a prefix. -/
theorem predictor {S : Set (Seq m j)} (h : CanHit r m S) :
    ∃ f : Seq m j → Fin m → Fin r → Fin j,
      (∀ w v i, (∀ a, a < i → w a = v a) → f w i = f v i) ∧
      ∀ w ∈ S, ∃ i b, f w i b = w i := by
  induction m with
  | zero =>
    rw [CanHit] at h
    exact ⟨fun _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, fun w hw => (h w hw).elim⟩
  | succ n ih =>
    rw [CanHit] at h
    obtain ⟨g,hg⟩ := h
    have e : ∀ t : Fin j, ∃ f : Seq n j → Fin n → Fin r → Fin j,
        (∀ w v i, (∀ a, a < i → w a = v a) → f w i = f v i) ∧
        ∀ w ∈ cylinder S t, (∀ a, g a ≠ t) → ∃ i b, f w i b = w i := by
      intro t
      by_cases good : ∀ a, g a ≠ t
      · obtain ⟨f,hf,wf⟩ := ih (hg t good)
        exact ⟨f,hf,fun w hw _ => wf w hw⟩
      · exact ⟨fun _ _ _ => t,fun _ _ _ _ => rfl,fun _ _ u => (good u).elim⟩
    choose f hf wf using e
    refine ⟨fun w => Fin.cons (α := fun _ => Fin r → Fin j) g (f (w 0) (Fin.tail w)), ?_, ?_⟩
    · intro w v i
      refine Fin.cases ?_ (fun a hpre => ?_) i
      · exact fun _ => rfl
      · simp only [Fin.cons_succ]
        rw [hpre 0 (Fin.succ_pos a)]
        exact hf _ _ _ a (fun b hb => hpre b.succ (Fin.succ_lt_succ_iff.mpr hb))
    · intro w hw
      by_cases good : ∀ a, g a ≠ w 0
      · have tail : Fin.tail w ∈ cylinder S (w 0) := by simpa [cylinder] using hw
        obtain ⟨i,b,hit⟩ := wf _ _ tail good
        exact ⟨i.succ,b,by simpa [Fin.tail] using hit⟩
      · obtain ⟨a,ha⟩ := not_forall.mp good
        exact ⟨0,a,not_ne_iff.mp ha⟩

structure Groups (m r d : ℕ) where
  part : Fin m → Fin r → Set (Fin d)
  unique : ∀ {p i a i' b}, p ∈ part i a → p ∈ part i' b → i = i' ∧ a = b

namespace Groups

variable {G : Groups m r d} {u v : Stream d} {w w' : Seq m j}

def occurs (G : Groups m r d) (x : Stream d) (i : Fin m) (t : ℕ) :=
  ∀ a, ∃ p ∈ G.part i a, x p = t

/-- All complete records use the first eligible event after the previous ones. -/
structure Reads (G : Groups m r d) (x : Stream d) (w : Seq m j) : Prop where
  inc : StrictMono w
  event : ∀ i, G.occurs x i (w i).val
  first : ∀ i (t : ℕ), (∀ b, b < i → (w b).val < t) → G.occurs x i t → (w i).val ≤ t

theorem occurs.transfer {i : Fin m} {t s : ℕ} (h : G.occurs u i t)
    (a : Agree u v s) (ht : t < s) : G.occurs v i t := by
  intro b
  obtain ⟨p,hp,e⟩ := h b
  exact ⟨p,hp,(a p (.inl (e.symm ▸ ht))).symm.trans e⟩

theorem Reads.prefix {s : ℕ} (hu : G.Reads u w) (hv : G.Reads v w')
    (a : Agree u v s) (i : Fin m) (hi : (w i).val < s) : w i = w' i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have prev (b) (hb : b < i) : w b = w' b :=
      ih b hb (lt_trans (hu.inc hb) hi)
    have h₁ := hv.first i _ (fun b hb => by rw [← prev b hb]; exact hu.inc hb)
      ((hu.event i).transfer a hi)
    have h₂ := hu.first i _ (fun b hb => by rw [prev b hb]; exact hv.inc hb)
      ((hv.event i).transfer a.symm (lt_of_le_of_lt h₁ hi))
    exact Fin.ext (le_antisymm h₂ h₁)

def labels (G : Groups m r d) : Set (Fin d) := {p | ∃ i a, p ∈ G.part i a}

/-- Play the word predictor on arrival streams, using each part only once. -/
theorem implement (G : Groups m r d) {S : Set (Seq m j)} (h : CanHit r m S) :
    ∃ P : Plan d, (∀ x p, P.mark x p → p ∈ G.labels) ∧
      ∀ x w, w ∈ S → G.Reads x w → P.covers x := by
  obtain ⟨f,hf,win⟩ := predictor h
  let mark : Stream d → Fin d → Prop := fun x p =>
    ∃ (w : Seq m j) (i : Fin m) (a : Fin r), G.Reads x w ∧
      p ∈ G.part i a ∧ x p = (w i).val ∧ f w i a = w i
  have safe : ∀ {x y : Stream d} {p}, mark x p → mark y p → Split x y p → False := by
    rintro x y p ⟨s,i,a,hx,pa,eqx,hit⟩ ⟨v,l,b,hy,pb,eqy,hit'⟩ ⟨ne,agree⟩
    obtain ⟨rfl,rfl⟩ := G.unique pa pb
    have same : ∀ t, t < i → s t = v t := by
      intro t pre
      rcases le_total (x p) (y p) with le|le
      · rw [min_eq_left le,eqx] at agree
        exact hx.prefix hy agree t (hx.inc pre)
      · rw [min_eq_right le,eqy] at agree
        exact (hy.prefix hx agree.symm t (hy.inc pre)).symm
    rw [hf s v i same,hit'] at hit
    exact ne (eqx.trans ((congrArg Fin.val hit.symm).trans eqy.symm))
  refine ⟨⟨mark,@safe⟩, ?_, ?_⟩
  · rintro x p ⟨_,i,a,_,hp,_⟩
    exact ⟨i,a,hp⟩
  · intro x w hw hr
    obtain ⟨i,b,hit⟩ := win w hw
    obtain ⟨p,hp,eq⟩ := hr.event i b
    exact ⟨p,w,i,b,hr,hp,eq,hit⟩

end Groups

end Adaptive
