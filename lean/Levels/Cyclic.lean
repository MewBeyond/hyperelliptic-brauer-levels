import Levels.Observations
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section

open Finset

namespace Levels

abbrev Cyc (e : ℕ) := ZMod (2^e)

theorem card_cyclic_layer (e b : ℕ) : Nat.card ↥(layer (Cyc e) b) = 2^(e-b) := by
  unfold layer multiples
  rw [IsAddCyclic.card_nsmulAddMonoidHom_range, Nat.card_zmod]
  by_cases h : b ≤ e
  · rw [Nat.gcd_eq_right (Nat.pow_dvd_pow 2 h), Nat.pow_div h (by decide)]
  · have he : e ≤ b := by omega
    rw [Nat.gcd_eq_left (Nat.pow_dvd_pow 2 he),Nat.div_self (by positivity),
      Nat.sub_eq_zero_of_le he,pow_zero]

theorem width_cyclic (e b : ℕ) : width (Cyc e) b = if b < e then 1 else 0 := by
  let C := Cyc e
  let D := ↥(layer C b)
  let E := ↥(slice C b)
  let F := ↥(torsion D 2)
  let φ : E ≃ F :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩, show (2:ℕ) • (⟨x.val,x.property.1⟩ : D) = 0
        from Subtype.ext (mem_slice.mp x.property).2⟩
      invFun := fun x => ⟨x.val.val, mem_slice.mpr ⟨x.val.property,
        congrArg (fun t : D => t.val) (show (2:ℕ) • x.val = 0 from x.property)⟩⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hc : Nat.card ↥(slice (Cyc e) b) = Nat.card ↥(torsion (↥(layer (Cyc e) b)) 2) :=
    Nat.card_congr φ
  unfold torsion at hc
  rw [card_slice,IsAddCyclic.card_nsmulAddMonoidHom_ker,card_cyclic_layer] at hc
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  dsimp only
  rw [hc]
  split
  next h => rw [Nat.gcd_eq_right (dvd_pow_self _ (by omega : e-b ≠ 0)),pow_one]
  next h => simp [Nat.sub_eq_zero_of_le (by omega : e ≤ b)]

end Levels
