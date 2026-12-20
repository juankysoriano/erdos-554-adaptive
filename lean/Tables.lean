import Records
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A finite counting version of the random-table argument. Forbidden words
may depend on the opponent and on the record. Distinct leaf records
use distinct coordinates in the table. No independence across opponents
or across descriptions is needed.
-/

namespace Adaptive.Tables
open Fintype
open Adaptive.Records
variable {H T Y W P D : Type} [Fintype H] [Fintype Y] [Fintype W]
    [Fintype P] [Fintype D] [DecidableEq H] [DecidableEq W] {b : ℕ}

private def failures (bad : H → Finset W) (f : P → H) : Finset (H → W) := by
  classical
  exact Finset.univ.filter fun F => Function.Injective f ∧ ∀ i, F (f i) ∈ bad (f i)

private theorem fails (bad : H → Finset W) (f : P → H) (F : H → W) :
    F ∈ failures bad f ↔ Function.Injective f ∧ ∀ i, F (f i) ∈ bad (f i) := by
  classical
  simp [failures]

private theorem count (bad : H → Finset W) (f : P → H)
    (small : ∀ h, (bad h).card ≤ b) :
    (failures bad f).card * card W ^ card P ≤ card W ^ card H * b ^ card P := by
  classical
  by_cases hf : Function.Injective f
  · have hi (i : P) : Nonempty (↥(bad (f i)) ↪ Fin b) :=
      Function.Embedding.nonempty_of_card_le (by simpa using small (f i))
    let enc (i : P) := Classical.choice (hi i)
    let encF (F : ↥(failures bad f)) (i : P) :=
      enc i ⟨F.val (f i), ((fails bad f _).mp F.property).2 i⟩
    let fill (x : ↥(failures bad f) × (P → W)) (h : H) :=
      if hh : ∃ i, f i = h then x.2 hh.choose else x.1.val h
    let code (x : ↥(failures bad f) × (P → W)) : (H → W) × (P → Fin b) :=
      (fill x, encF x.1)
    have hfill (x : ↥(failures bad f) × (P → W)) (i : P) : fill x (f i) = x.2 i := by
      have hh : ∃ a, f a = f i := ⟨i,rfl⟩
      dsimp [fill]
      rw [dite_eq_left hh, hf hh.choose_spec]
    have inj : Function.Injective code := by
      intro x y he
      have h₁ : fill x = fill y := congrArg Prod.fst he
      have h₂ : encF x.1 = encF y.1 := congrArg Prod.snd he
      apply Prod.ext
      · apply Subtype.ext
        funext h
        by_cases hit : ∃ i, f i = h
        · obtain ⟨i,rfl⟩ := hit
          exact congrArg Subtype.val ((enc i).injective (congrFun h₂ i))
        · simpa [fill,hit] using congrFun h₁ h
      · funext i
        rw [← hfill x,← hfill y,h₁]
    simpa only [card_prod,card_coe,card_fun,card_fin] using card_le_of_injective code inj
  · have he : failures bad f = ∅ := by
      ext F
      simp [fails,hf]
    simp [he]

/-- Every opponent and every indicated injective description has a
    leaf whose table entry is allowed. -/
theorem avoid [Nonempty W] (bad : Y → H → Finset W) (f : D → P → H)
    (small : ∀ y h, (bad y h).card ≤ b)
    (cost : card Y * card D * b ^ card P < card W ^ card P) :
    ∃ F : H → W, ∀ y z, Function.Injective (f z) → ∃ i, F (f z i) ∉ bad y (f z i) := by
  classical
  by_contra! h
  let sets (u : Y × D) := failures (bad u.1) (f u.2)
  have incl : (Finset.univ : Finset (H → W)) ⊆ Finset.univ.biUnion sets := by
    intro F _
    obtain ⟨y,z,hi,hb⟩ := h F
    exact Finset.mem_biUnion.mpr ⟨(y,z),Finset.mem_univ _,(fails _ _ _).mpr ⟨hi,hb⟩⟩
  have hc := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  rw [Finset.card_univ,card_fun] at hc
  have hn := Nat.mul_le_mul_right (card W ^ card P) hc
  rw [Finset.sum_mul] at hn
  have hsum : (∑ u : Y × D, (sets u).card * card W ^ card P) ≤
      ∑ _u : Y × D, card W ^ card H * b ^ card P :=
    Finset.sum_le_sum fun u _ => count _ _ (small u.1)
  have hp := hn.trans hsum
  rw [Finset.sum_const,Finset.card_univ,card_prod] at hp
  simp at hp
  have hlt := Nat.mul_lt_mul_of_pos_left cost (show 0 < card W ^ card H by
    exact Nat.pow_pos card_pos)
  exact (not_lt_of_ge hp) ((show card Y * card D * (card W ^ card H * b ^ card P) =
    card W ^ card H * (card Y * card D * b ^ card P) from by ac_rfl).trans_lt hlt)


/-- The companion reduction for an unstructured list of heavy witnesses. -/
theorem short_list [Nonempty W] {L : ℕ} (bad : Y → H → Finset W)
    (small : ∀ y h, (bad y h).card ≤ b)
    (cost : card Y * card H ^ L * b ^ L < card W ^ L) :
    ∃ F : H → W, ∀ y, (Finset.univ.filter fun h => F h ∈ bad y h).card < L := by
  classical
  have hc : card Y * card (Fin L → H) * b ^ card (Fin L) < card W ^ card (Fin L) := by
    rwa [card_pi_const,card_fin]
  obtain ⟨F,hF⟩ := avoid bad (fun z => z) small hc
  refine ⟨F,fun y => ?_⟩
  by_contra! h
  let R := Finset.univ.filter fun x => F x ∈ bad y x
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin L) ≤ card ↥R by rw [card_fin,card_coe]; exact h)
  let f : Fin L → H := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  obtain ⟨i,hi⟩ := hF y f inj
  exact hi (Finset.mem_filter.mp (e i).property).2

/-- Count a miss on a prescribed injection of m distinct coordinates.
    The extra factor on the left avoids using truncated division. -/
theorem word_bound {m : ℕ} (e : Fin m ↪ H) (y : H → W) :
    (Finset.univ.filter fun F : H → W => ∀ i, F (e i) ≠ y (e i)).card * card W ^ m ≤
      card W ^ card H * (card W - 1) ^ m := by
  classical
  let wrong (h : H) := Finset.univ.erase (y h)
  have he : failures wrong e =
      (Finset.univ.filter fun F : H → W => ∀ i, F (e i) ≠ y (e i)) := by
    ext F
    simp [fails,e.injective,wrong]
  have h := count (b := card W - 1) wrong e (by
    intro x
    simp [wrong, Finset.card_erase_of_mem])
  rwa [card_fin,he] at h

variable [Fintype T] [Nonempty T] [DecidableEq T] {r n : ℕ}

omit [Fintype H] [Fintype D] [Fintype P] [DecidableEq H] in
theorem hit_survivors [Nonempty W] (hr : 1 ≤ r)
    (bad : Y → (Fin n → T) → Finset W)
    (small : ∀ y h, (bad y h).card ≤ b)
    (cost : card Y * card T ^ (2*((r+1)^n-1)) * b ^ ((r+1)^n) < card W ^ ((r+1)^n)) :
    ∃ F : (Fin n → T) → W, ∀ y, CanHit r n {h | F h ∈ bad y h} := by
  classical
  have paid : card Y * card (Description T r n) * b ^ card (Fin n → Fin (r+1)) <
      card W ^ card (Fin n → Fin (r+1)) := by
    rw [card_pi_const,card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (small_description_family hr n))) cost
  obtain ⟨F,hF⟩ := avoid bad (leaf r n) small paid
  refine ⟨F,fun y => ?_⟩
  by_contra no
  obtain ⟨d,hd,hm⟩ := obstruction _ no
  obtain ⟨p,hp⟩ := hF y d hd
  exact hp (hm p)

end Adaptive.Tables
