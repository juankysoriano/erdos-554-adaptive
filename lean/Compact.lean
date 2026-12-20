import Tables
import Mathlib.Data.Finset.Powerset

/-! A description using one unordered set per branching node.
    This replaces an ordered list of labels by a binomial coefficient. -/

namespace Adaptive.Compact
open Fintype Records
variable {T : Type} {r n : ℕ}

abbrev Choices (T : Type) (r : ℕ) := {s : Finset T // s.card = r+1}

def Tree (T : Type) (r : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Choices T r × (Fin (r+1) → Tree T r n)

noncomputable def branch (s : Choices T r) : Fin (r+1) ↪ T :=
  (Finset.equivFinOfCardEq s.property).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

theorem mem (s : Choices T r) (i : Fin (r+1)) : branch s i ∈ s.val :=
  ((Finset.equivFinOfCardEq s.property).symm i).property

noncomputable def path (r : ℕ) :
    (n : ℕ) → Tree T r n → (Fin n → Fin (r+1)) → Fin n → T
  | 0, _, _ => Fin.elim0
  | n+1, d, p => Fin.cons (α := fun _ => T) (branch d.1 (p 0))
      (path r n (d.2 (p 0)) (Fin.tail p))

variable [Fintype T] [Nonempty T] [DecidableEq T]
private theorem branches {S : Set (Fin (n+1) → T)} (h : ¬ CanHit r (n+1) S) :
    ∃ s : Choices T r, ∀ i, ¬ CanHit r n (cylinder S (branch s i)) := by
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
  let f : Fin (r+1) → T := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let s : Choices T r := ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf,
    Finset.card_univ, card_fin]⟩
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show branch s i ∈ Finset.univ.image f from mem s i)
  rw [← hj]
  exact (e j).property

theorem obstruction (S : Set (Fin n → T)) (h : ¬ CanHit r n S) :
    ∃ d : Tree T r n, Function.Injective (path r n d) ∧ ∀ p, path r n d p ∈ S := by
  induction n with
  | zero =>
    rw [CanHit] at h
    push Not at h
    obtain ⟨w, hw⟩ := h
    refine ⟨(), fun x y _ => Subsingleton.elim _ _, fun p => ?_⟩
    rwa [show path r 0 (T := T) () p = w from Subsingleton.elim ..]
  | succ n ih =>
    obtain ⟨b,hb⟩ := branches h
    choose d hd hmem using fun i => ih _ (hb i)
    refine ⟨(b, d), ?_, fun p => hmem (p 0) (Fin.tail p)⟩
    intro x y he
    have e : x 0 = y 0 := by
      apply (branch b).injective
      simpa only [path, Fin.cons_zero] using congrFun he 0
    have htail : Fin.tail x = Fin.tail y := by
      apply hd (y 0)
      funext i
      simpa only [path, Fin.cons_succ, e] using congrFun he i.succ
    calc
      x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = y := by rw [e, htail, Fin.cons_self_tail]

noncomputable instance treeFintype (n : ℕ) :
    Fintype (Tree T r n) := by
  induction n with
  | zero => exact (inferInstance : Fintype Unit)
  | succ n ih =>
    letI := ih
    exact (inferInstance : Fintype (Choices T r × (Fin (r+1) → Tree T r n)))

def nodes (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + nodes r n * (r+1)

theorem nodes_mul (r n : ℕ) : nodes r n * r + 1 = (r+1)^n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes,pow_succ,← ih]
    ring

omit [Nonempty T] [DecidableEq T] in
theorem count (n : ℕ) :
    card (Tree T r n) = (card T).choose (r+1) ^ nodes r n := by
  induction n with
  | zero =>
    change card Unit = _ ^ 0
    simp
  | succ n ih =>
    change card (Choices T r × (Fin (r+1) → Tree T r n)) = _
    rw [card_prod, card_pi_const, ih, nodes, pow_add _ 1 (nodes r n * (r+1)), pow_one, pow_mul]
    exact congrArg (fun z => z * ((card T).choose (r+1)^nodes r n)^(r+1))
      (Fintype.card_finset_len (α := T) (r+1))

variable {Y W : Type} [Fintype Y] [Fintype W] [DecidableEq W] {b : ℕ}

theorem hit_survivors [Nonempty W]
    (bad : Y → (Fin n → T) → Finset W)
    (small : ∀ y h, (bad y h).card ≤ b)
    (cost : card Y * (card T).choose (r+1) ^ nodes r n * b ^ ((r+1)^n) <
      card W ^ ((r+1)^n)) :
    ∃ F : (Fin n → T) → W, ∀ y, CanHit r n {h | F h ∈ bad y h} := by
  classical
  have paid : card Y * card (Tree T r n) * b ^ card (Fin n → Fin (r+1)) <
      card W ^ card (Fin n → Fin (r+1)) := by
    rwa [card_pi_const,card_fin,count]
  obtain ⟨F,hF⟩ := Tables.avoid bad (path r n) small paid
  refine ⟨F,fun y => ?_⟩
  by_contra no
  obtain ⟨d,hd,hm⟩ := obstruction _ no
  obtain ⟨p,hp⟩ := hF y d hd
  exact hp (hm p)

end Adaptive.Compact
