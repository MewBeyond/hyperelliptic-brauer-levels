import Levels.Observations

noncomputable section

open Finset

namespace Levels

variable {ι : Type} (V : ι → Type) [∀ i, AddCommGroup (V i)]

theorem pi_slice {f : ∀ i, V i} (b : ℕ) :
    f ∈ slice (∀ i, V i) b ↔ ∀ i, f i ∈ slice (V i) b := by
  constructor
  · intro h i
    obtain ⟨⟨y,rfl⟩,hy⟩ := mem_slice.mp h
    exact mem_slice.mpr ⟨mem_mult.mpr ⟨y i,rfl⟩,congrFun hy i⟩
  · intro h
    choose y hy using (fun i => mem_mult.mp (mem_slice.mp (h i)).1)
    exact mem_slice.mpr ⟨mem_mult.mpr ⟨y,funext hy⟩,funext fun i => (mem_slice.mp (h i)).2⟩

theorem width_pi [Fintype ι] [∀ i, Finite (V i)] (b : ℕ) :
    width (∀ i, V i) b = ∑ i, width (V i) b := by
  let e : ↥(slice (∀ i, V i) b) ≃ (∀ i, ↥(slice (V i) b)) :=
    { toFun := fun x i => ⟨x.val i,(pi_slice V b).mp x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val,(pi_slice V b).mpr fun i => (x i).property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have h := Nat.card_congr e
  rw [card_slice,Nat.card_pi] at h
  simp only [card_slice,prod_pow_eq_pow_sum] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

end Levels
