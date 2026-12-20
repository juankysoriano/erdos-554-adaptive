import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A record is a word of length n. Each round permits r predictions of the
next symbol before it is read. A loss forces a full (r+1)-ary tree.
The proof counts labelled descriptions and proves that all leaves
in the extracted obstruction are distinct records from the input.
-/

namespace Adaptive.Records
open Fintype
variable {T : Type} {r n : ℕ}

def cylinder (S : Set (Fin (n+1) → T)) (t : T) : Set (Fin n → T) :=
  {w | Fin.cons (α := fun _ => T) t w ∈ S}

/-- Each continuation is selected only after the next entry is seen. -/
def CanHit (r : ℕ) : (n : ℕ) → Set (Fin n → T) → Prop
  | 0, S => ∀ x, x ∉ S
  | n+1, S => ∃ g : Fin r → T, ∀ t, (∀ a, g a ≠ t) → CanHit r n (cylinder S t)

/-- Allow duplicate labels in a description. The extraction theorem
    below shows injectivity of the leaf map for the chosen description. -/
def Description (T : Type) (r : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => (Fin (r+1) → T) × (Fin (r+1) → Description T r n)

def leaf (r : ℕ) : (n : ℕ) → Description T r n → (Fin n → Fin (r+1)) → Fin n → T
  | 0, _, _ => Fin.elim0
  | n+1, d, p => Fin.cons (α := fun _ => T) (d.1 (p 0)) (leaf r n (d.2 (p 0)) (Fin.tail p))

variable [Fintype T] [Nonempty T]

private theorem branches {S : Set (Fin (n+1) → T)} (h : ¬ CanHit r (n+1) S) :
    ∃ b : Fin (r+1) ↪ T, ∀ i, ¬ CanHit r n (cylinder S (b i)) := by
  classical
  let B := {t : T // ¬ CanHit r n (cylinder S t)}
  have hc : r+1 ≤ card B := by
    by_contra! hsmall
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show card B ≤ card (Fin r) by rw [card_fin]; omega)
    apply h
    rw [CanHit]
    let g : Fin r → T := fun i =>
      if u : ∃ t, e t = i then u.choose.val else Classical.arbitrary T
    refine ⟨g, fun t ht => ?_⟩
    by_contra bad
    let x : B := ⟨t, bad⟩
    apply ht (e x)
    have hex : ∃ y, e y = e x := ⟨x, rfl⟩
    dsimp [g]
    rw [dite_eq_left hex, e.injective hex.choose_spec]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (r+1)) ≤ card B by rwa [card_fin])
  exact ⟨e.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => (e i).property⟩

theorem obstruction (S : Set (Fin n → T)) (h : ¬ CanHit r n S) :
    ∃ d : Description T r n, Function.Injective (leaf r n d) ∧ ∀ p, leaf r n d p ∈ S := by
  induction n with
  | zero =>
    rw [CanHit] at h
    push Not at h
    obtain ⟨w, hw⟩ := h
    refine ⟨(), fun x y _ => Subsingleton.elim _ _, fun p => ?_⟩
    rwa [show leaf r 0 (T := T) () p = w from Subsingleton.elim ..]
  | succ n ih =>
    obtain ⟨b,hb⟩ := branches h
    choose d hd hmem using fun i => ih _ (hb i)
    refine ⟨(b, d), ?_, fun p => hmem (p 0) (Fin.tail p)⟩
    intro x y he
    have e : x 0 = y 0 := by
      apply b.injective
      simpa only [leaf, Fin.cons_zero] using congrFun he 0
    have htail : Fin.tail x = Fin.tail y := by
      apply hd (y 0)
      funext i
      simpa only [leaf, Fin.cons_succ, e] using congrFun he i.succ
    calc
      x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = y := by rw [e, htail, Fin.cons_self_tail]

noncomputable instance descriptionFintype [DecidableEq T] (n : ℕ) :
    Fintype (Description T r n) := by
  induction n with
  | zero => exact (inferInstance : Fintype Unit)
  | succ n ih =>
    letI := ih
    exact (inferInstance : Fintype ((Fin (r+1) → T) × (Fin (r+1) → Description T r n)))

def edgeCount (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (r+1) + edgeCount r n * (r+1)

omit [Nonempty T] in
theorem description_count [DecidableEq T] (n : ℕ) :
    card (Description T r n) = card T ^ edgeCount r n := by
  induction n with
  | zero =>
    change card Unit = card T ^ 0
    simp
  | succ n ih =>
    change card ((Fin (r+1) → T) × (Fin (r+1) → Description T r n)) = _
    rw [card_prod, card_pi_const, card_pi_const, ih, ← pow_mul, ← pow_add, edgeCount]

theorem edge_bound (hr : 1 ≤ r) (n : ℕ) : edgeCount r n + 2 ≤ 2 * (r+1)^n := by
  induction n with
  | zero => simp [edgeCount]
  | succ n ih =>
    rw [edgeCount, pow_succ]
    nlinarith [Nat.mul_le_mul_right (r+1) ih]

theorem small_description_family [DecidableEq T] (hr : 1 ≤ r) (n : ℕ) :
    card (Description T r n) ≤ card T ^ (2*((r+1)^n-1)) := by
  rw [description_count]
  exact Nat.pow_le_pow_right Fintype.card_pos (by have := edge_bound hr n; omega)

end Adaptive.Records
