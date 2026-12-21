import Levels.Hyperbolic

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G]

theorem layer_slice {L j : ℕ} (x : ↥(layer G L)) :
    x ∈ slice ↥(layer G L) j ↔ x.val ∈ slice G (L+j) := by
  constructor
  · intro h
    obtain ⟨⟨y,rfl⟩,h0⟩ := mem_slice.mp h
    obtain ⟨z,hz⟩ := mem_mult.mp y.property
    refine mem_slice.mpr ⟨mem_mult.mpr ⟨z,?_⟩,congrArg Subtype.val h0⟩
    rw [pow_add,mul_comm,mul_smul,hz]; rfl
  · intro h
    obtain ⟨⟨y,hy⟩,h0⟩ := mem_slice.mp h
    change (2^(L+j) : ℕ) • y = x.val at hy
    rw [pow_add,mul_comm,mul_smul] at hy
    exact mem_slice.mpr ⟨mem_mult.mpr ⟨⟨_,mem_mult.mpr ⟨y,rfl⟩⟩,Subtype.ext hy⟩,Subtype.ext h0⟩

theorem width_shift [Finite G] (L j : ℕ) :
    width ↥(layer G L) j = width G (L+j) := by
  have hi (x : ↥(slice G (L+j))) : x.val ∈ layer G L :=
    layer_anti (by omega : L ≤ L+j) (mem_slice.mp x.property).1
  let f : ↥(slice ↥(layer G L) j) ≃ ↥(slice G (L+j)) :=
    { toFun := fun x => ⟨x.val.val,(layer_slice x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val,hi x⟩,(layer_slice _).mpr x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have he := Nat.card_congr f
  rw [card_slice,card_slice] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

theorem residual_class [Finite G] {U : Type} [AddCommGroup U] [Finite U]
    (hp : Primary G) (hu : Primary U) (L : ℕ) :
    Nonempty (↥(layer G L) ≃+ U) ↔ (fun j => width G (L+j)) = width U := by
  rw [iso_criterion (restrict_primary hp _) hu]
  simp_rw [← width_shift]

end Levels
