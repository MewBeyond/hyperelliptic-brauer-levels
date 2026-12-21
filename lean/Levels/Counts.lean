import Levels.Widths

noncomputable section

open Finset

namespace Levels

open scoped Classical

def number {α : Type} (p : α → Prop) := Nat.card (Subtype p)

variable {α : Type}

theorem number_congr {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    number p = number q := Nat.card_congr (Equiv.subtypeEquivRight h)

theorem number_all {p : α → Prop} (h : ∀ x, p x) : number p = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

theorem number_part [Finite α] (p q : α → Prop) :
    number p = number (fun x => p x ∧ q x) + number (fun x => p x ∧ ¬ q x) := by
  have h := Nat.card_congr (Equiv.sumCompl (fun a : Subtype p => q a.val))
  rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a => ¬ q a))] at h
  exact h.symm

theorem number_diff [Finite α] (p q : α → Prop) (h : ∀ x, q x → p x) :
    number (fun x => p x ∧ ¬ q x) = number p - number q := by
  rw [number_part p q, number_congr (p := fun x => p x ∧ q x)
    (q := q) (fun x => and_iff_right_of_imp (h x))]
  omega

theorem number_single (P : Prop) (a : α) :
    number (fun x => x = a ∧ P) = if P then 1 else 0 := by
  split
  next hp =>
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩,⟨⟨a,rfl,hp⟩⟩⟩
    exact Subtype.ext (x.property.1.trans y.property.1.symm)
  next hp =>
    letI : IsEmpty {x : α // x = a ∧ P} := ⟨fun x => hp x.property.2⟩
    exact Nat.card_of_isEmpty

theorem number_pos [Finite α] {p : α → Prop} :
    0 < number p ↔ ∃ x, p x := by
  change 0 < Nat.card (Subtype p) ↔ _
  rw [Nat.card_pos_iff]
  simp [nonempty_subtype]
  exact fun _ _ => inferInstance

end Levels
