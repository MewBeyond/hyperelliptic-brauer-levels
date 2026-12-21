import Levels.FirstFailure
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index

noncomputable section

open Finset

namespace Levels

def torsion (G : Type) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom n).ker

def slice (G : Type) [AddCommGroup G] (b : ℕ) : AddSubgroup G :=
  layer G b ⊓ torsion G 2

variable {G : Type} [AddCommGroup G] {b : ℕ}

theorem mem_slice {x : G} :
    x ∈ slice G b ↔ x ∈ layer G b ∧ (2 : ℕ) • x = 0 := Iff.rfl

instance sliceModule (G : Type) [AddCommGroup G] (b : ℕ) :
    Module Bit ↥(slice G b) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (mem_slice.mp x.property).2)

def width (G : Type) [AddCommGroup G] (b : ℕ) : ℕ :=
  Module.finrank Bit ↥(slice G b)

theorem cardBit (V : Type) [AddCommGroup V] [Module Bit V] [Finite V] :
    Nat.card V = 2 ^ Module.finrank Bit V := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod]

theorem card_slice (G : Type) [AddCommGroup G] [Finite G] (b : ℕ) :
    Nat.card ↥(slice G b) = 2 ^ width G b := cardBit _

def IndependentAt (G : Type) [AddCommGroup G] (k b : ℕ) : Prop :=
  ∃ v : Fin k → ↥(slice G b), LinearIndependent Bit v

theorem independent_iff [Finite G] (k b : ℕ) :
    IndependentAt G k b ↔ k ≤ width G b := by
  constructor
  · rintro ⟨v,hv⟩
    simpa [width] using hv.fintype_card_le_finrank
  · intro h
    exact ⟨_, (Module.finBasis Bit ↥(slice G b)).linearIndependent.comp (Fin.castLE h)
      (Fin.castLE_injective _)⟩

theorem width_anti [Finite G] (i j : ℕ) (h : i ≤ j) : width G j ≤ width G i := by
  have incl : slice G j ≤ slice G i := inf_le_inf_right _ (layer_anti h)
  let f : ↥(slice G j) → ↥(slice G i) := fun x => ⟨x.val, incl x.property⟩
  have he : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun y : ↥(slice G i) => y.val) e)
  have hc := Nat.card_le_card_of_injective f he
  rw [card_slice, card_slice] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem layer_step {x : G} (hx : x ∈ layer G b) : (2 : ℕ) • x ∈ layer G (b+1) := by
  obtain ⟨z,rfl⟩ := mem_mult.mp hx
  exact mem_mult.mpr ⟨z, by rw [pow_succ', mul_smul]⟩

theorem step_onto {y : G} (hy : y ∈ layer G (b+1)) :
    ∃ x ∈ layer G b, (2 : ℕ) • x = y := by
  obtain ⟨z,rfl⟩ := mem_mult.mp hy
  exact ⟨_,mem_mult.mpr ⟨z,rfl⟩,by rw [pow_succ', mul_smul]⟩

end Levels
