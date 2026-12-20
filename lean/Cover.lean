import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
Colouring a pair of blocks from a two-sided cover. Time is zero-based.
The no-repeat rule is stated for arbitrary streams, even outside the list
against which a local guessing rule was designed.
-/

namespace Adaptive

variable {d s : ℕ} {C V : Type}

/-- Two streams have identical observations strictly before time t. -/
def Agree (x y : C → ℕ) (t : ℕ) : Prop :=
  ∀ c, x c < t ∨ y c < t → x c = y c

def Split (x y : C → ℕ) (c : C) : Prop :=
  x c ≠ y c ∧ Agree x y (min (x c) (y c))

theorem Split.pull {x y : C → ℕ} {a : Fin d → C} {p : Fin d}
    (h : Split x y (a p)) : Split (x ∘ a) (y ∘ a) p :=
  ⟨h.1, fun q => h.2 (a q)⟩

abbrev Stream (d : ℕ) := Fin d → ℕ

def InRange (s : ℕ) (x : Stream d) : Prop := ∀ p, x p < s

/-- A strategy can depend on the entire stream of the player who knows it.
    Its second argument is the stream being guessed. -/
structure Rule (d : ℕ) where
  guess : Stream d → Stream d → ℕ → Fin d → Prop
  causal : ∀ a x y t, Agree x y t → ∀ p, guess a x t p → guess a y t p
  once : ∀ a x p t u, guess a x t p → guess a x u p → t = u

def Rule.hits (R : Rule d) (a x : Stream d) (p : Fin d) : Prop :=
  R.guess a x (x p) p

theorem Rule.separates (R : Rule d) {x y a : Stream d} {p : Fin d}
    (h : Split x y p) (hx : R.hits a x p) (hy : R.hits a y p) : False := by
  rcases le_total (x p) (y p) with hl | hl
  · have hh := h.2
    rw [min_eq_left hl] at hh
    exact h.1 (R.once a y p _ _ (R.causal a x y _ hh p hx) hy)
  · have hh := h.2
    rw [min_eq_right hl] at hh
    have hs : Agree y x (y p) := fun c h' => (hh c h'.symm).symm
    exact h.1 (R.once a x p _ _ hx (R.causal a y x _ hs p hy))

structure Cover (d s : ℕ) where
  left : Rule d
  right : Rule d
  wins : ∀ x y, InRange s x → InRange s y →
    (∃ p, left.hits y x p) ∨ ∃ p, right.hits x y p

/-- The diagonal of the symmetric colouring is ignored. -/
structure Stage (C V : Type) (P : Finset C) (j : ℕ) where
  time : V → C → ℕ
  bound : ∀ v c, c ∈ P → time v c < j
  col : V → V → C
  sym : ∀ v w, col v w = col w v
  palette : ∀ v w, v ≠ w → col v w ∈ P
  splits : ∀ v w, v ≠ w → Split (time v) (time w) (col v w)
  triangle : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    col x y = col x z → col x y = col y z → False

def Opposite (A B : Finset C) (c : C) : Prop :=
  (c ∈ B ∧ c ∉ A) ∨ (c ∈ A ∧ c ∉ B)

variable [DecidableEq C] {P A B : Finset C} {j : ℕ}

structure Bridge (X : Stage C V (P \ A) j) (Y : Stage C V (P \ B) j) where
  edge : V → V → C
  crosses : ∀ v w, Opposite A B (edge v w)
  safeL : ∀ u v w, u ≠ v → X.col u v = edge u w → X.col u v = edge v w → False
  safeR : ∀ u v w, u ≠ v → Y.col u v = edge w u → Y.col u v = edge w v → False

def Bridge.flip {X : Stage C V (P \ A) j} {Y : Stage C V (P \ B) j}
    (b : Bridge X Y) : Bridge Y X where
  edge u v := b.edge v u
  crosses u v := (b.crosses v u).symm
  safeL := b.safeR
  safeR := b.safeL

private theorem select (A B : Finset C) (h : d ≤ (B \ A).card) :
    ∃ a : Fin d ↪ C, ∀ i, a i ∈ B ∧ a i ∉ A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥(B \ A) by simpa using h)
  exact ⟨e.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => Finset.mem_sdiff.mp (e i).2⟩

private theorem separated (R : Rule d) (X : Stage C V (P \ A) j)
    (a : Fin d ↪ C) {u v : V} {z : Stream d} (hne : u ≠ v)
    (h₁ : ∃ i, X.col u v = a i ∧ R.hits z (X.time u ∘ a) i)
    (h₂ : ∃ i, X.col u v = a i ∧ R.hits z (X.time v ∘ a) i) : False := by
  obtain ⟨i,hi,hu⟩ := h₁
  obtain ⟨l,hl,hv⟩ := h₂
  have eq := a.injective (hl.symm.trans hi)
  subst l
  have hs := X.splits u v hne
  rw [hi] at hs
  exact R.separates hs.pull hu hv

theorem bridge_exists (game : Cover d s) (hjs : j ≤ s)
    (ha : A ⊆ P) (hb : B ⊆ P) (hl : d ≤ (B \ A).card) (hr : d ≤ (A \ B).card)
    (X : Stage C V (P \ A) j) (Y : Stage C V (P \ B) j) : Nonempty (Bridge X Y) := by
  obtain ⟨a,ma⟩ := select A B hl
  obtain ⟨b,mb⟩ := select B A hr
  let x (u : V) := X.time u ∘ a
  let y (v : V) := Y.time v ∘ b
  have win (u v : V) : ∃ c : C,
      (∃ i, c = a i ∧ game.left.hits (y v) (x u) i) ∨
      (∃ i, c = b i ∧ game.right.hits (x u) (y v) i) := by
    have hx : InRange s (x u) := fun i =>
      (X.bound u (a i) (Finset.mem_sdiff.mpr ⟨hb (ma i).1, (ma i).2⟩)).trans_le hjs
    have hy : InRange s (y v) := fun i =>
      (Y.bound v (b i) (Finset.mem_sdiff.mpr ⟨ha (mb i).1, (mb i).2⟩)).trans_le hjs
    rcases game.wins _ _ hx hy with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact ⟨a i, Or.inl ⟨i,rfl,hi⟩⟩
    · exact ⟨b i, Or.inr ⟨i,rfl,hi⟩⟩
  choose e he using win
  have lhit (u w : V) {c : C} (hc : c ∉ A) (eq : c = e u w) :
      ∃ i, c = a i ∧ game.left.hits (y w) (x u) i := by
    subst c
    rcases he u w with h | ⟨i,hi,_⟩
    · exact h
    · exact False.elim (hc (hi.symm ▸ (mb i).1))
  have rhit (v w : V) {c : C} (hc : c ∉ B) (eq : c = e w v) :
      ∃ i, c = b i ∧ game.right.hits (x w) (y v) i := by
    subst c
    rcases he w v with ⟨i,hi,_⟩ | h
    · exact False.elim (hc (hi.symm ▸ (ma i).1))
    · exact h
  refine ⟨e, ?_, ?_, ?_⟩
  · intro u v
    rcases he u v with ⟨i,hi,_⟩ | ⟨i,hi,_⟩
    · rw [hi]
      exact Or.inl (ma i)
    · rw [hi]
      exact Or.inr (mb i)
  · intro u v w hn hu hv
    have hc := (Finset.mem_sdiff.mp (X.palette u v hn)).2
    exact separated game.left X a hn (lhit u w hc hu) (lhit v w hc hv)
  · intro u v w hn hu hv
    have hc := (Finset.mem_sdiff.mp (Y.palette u v hn)).2
    exact separated game.right Y b hn (rhit u w hc hu) (rhit v w hc hv)

end Adaptive
