import Levels.Counts

noncomputable section

open Finset

namespace Levels.Mat

abbrev Space (n : ℕ) := Vect (Fin n)
abbrev Form (n : ℕ) := {A : Forms (Space n) // Alt A}
abbrev Row (n : ℕ) := Module.Dual Bit (Space n)
abbrev rad {n : ℕ} (A : Form n) := LinearMap.ker A.val
def nullity {n : ℕ} (A : Form n) : ℕ := Module.finrank Bit ↥(rad A)

variable {n : ℕ}

instance rowFinite (n : ℕ) : Finite (Row n) :=
  Finite.of_injective (fun f : Row n => fun x => f x)
    (fun _ _ h => LinearMap.ext (congrFun h))

instance formFinite (n : ℕ) : Finite (Form n) :=
  Finite.of_injective (fun f : Form n => fun x y => f.val x y)
    (fun _ _ h => Subtype.ext (LinearMap.ext (fun x => LinearMap.ext (congrFun (congrFun h x)))))

instance formZero (n : ℕ) : Zero (Form n) := ⟨⟨0,fun _ => rfl⟩⟩

theorem space_dim (n : ℕ) : Module.finrank Bit (Space n) = n := by
  simp [Space,Vect]

theorem row_dim (n : ℕ) : Module.finrank Bit (Row n) = n := by
  unfold Row
  rw [Subspace.dual_finrank_eq,space_dim]

theorem balance (A : Form n) :
    Module.finrank Bit (LinearMap.range A.val) + nullity A = n := by
  rw [nullity,rad,LinearMap.finrank_range_add_finrank_ker,space_dim]

theorem nullity_le (A : Form n) : nullity A ≤ n :=
  (Nat.le_add_left _ _).trans (balance A).le

theorem range_eq (A : Form n) :
    LinearMap.range A.val = (rad A).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [Alt.flip A.property,LinearMap.mem_ker.mp hy]
    rfl
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (rad A)
    rw [space_dim] at h
    have hh := balance A
    unfold nullity at hh
    rw [Nat.add_comm] at h
    exact le_of_eq (Nat.add_right_cancel (h.trans hh.symm))

theorem exists_one {A : Form n} {f : Row n} (hn : f ∉ LinearMap.range A.val) :
    ∃ x ∈ rad A, f x = 1 := by
  rw [range_eq,Submodule.mem_dualAnnihilator] at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  exact ⟨x,hx,(show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ he⟩

theorem count_rows (n : ℕ) : Nat.card (Row n) = 2^n := by
  rw [cardBit,row_dim]

theorem count_rad (A : Form n) : Nat.card ↥(rad A) = 2^nullity A := cardBit _

theorem count_forms_pos (n : ℕ) : 0 < Nat.card (Form n) := Nat.card_pos

end Levels.Mat
