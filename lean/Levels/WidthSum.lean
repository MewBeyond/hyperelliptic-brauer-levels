import Levels.Rigidity

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G U : Type} [AddCommGroup G] [AddCommGroup U]

theorem prod_slice {x : G × U} {i : ℕ} :
    x ∈ slice (G × U) i ↔ x.1 ∈ slice G i ∧ x.2 ∈ slice U i := by
  constructor
  · intro h
    obtain ⟨⟨z,rfl⟩,hz⟩ := mem_slice.mp h
    exact ⟨mem_slice.mpr ⟨mem_mult.mpr ⟨z.1,rfl⟩,congrArg Prod.fst hz⟩,
      mem_slice.mpr ⟨mem_mult.mpr ⟨z.2,rfl⟩,congrArg Prod.snd hz⟩⟩
  · rintro ⟨h,k⟩
    obtain ⟨⟨y,hy⟩,hy'⟩ := mem_slice.mp h
    obtain ⟨⟨z,hz⟩,hz'⟩ := mem_slice.mp k
    exact mem_slice.mpr ⟨mem_mult.mpr ⟨(y,z),Prod.ext hy hz⟩,Prod.ext hy' hz'⟩

theorem width_sum [Finite G] [Finite U] (i : ℕ) :
    width (G × U) i = width G i + width U i := by
  let e : ↥(slice (G × U) i) ≃ ↥(slice G i) × ↥(slice U i) :=
    { toFun := fun x => (⟨x.val.1,(prod_slice.mp x.property).1⟩,
        ⟨x.val.2,(prod_slice.mp x.property).2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),prod_slice.mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hc := Nat.card_congr e
  rw [Nat.card_prod,card_slice,card_slice,card_slice,← pow_add] at hc
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc

end Levels
