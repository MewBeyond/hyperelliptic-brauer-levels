import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

noncomputable section

open Finset
namespace Levels

abbrev Bit := ZMod 2
abbrev Vect (ι : Type) := ι → Bit
abbrev Forms (V : Type) [AddCommGroup V] [Module Bit V] := V →ₗ[Bit] V →ₗ[Bit] Bit

@[simp] theorem bitPair (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem bitSame {x y : Bit} (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans (bitPair y).symm)

variable {V : Type} [AddCommGroup V] [Module Bit V]

def Alt (B : Forms V) : Prop := ∀ v, B v v = 0

theorem Alt.flip {B : Forms V} (hb : Alt B) (x y : V) : B x y = B y x := by
  symm
  apply bitSame
  have hx := hb (x + y)
  simpa only [map_add, LinearMap.add_apply, hb x, hb y, zero_add, add_zero] using hx

@[simp] theorem binaryModulePair (x : V) : x + x = 0 := by
  rw [← two_smul Bit, show (2 : Bit) = 0 by decide, zero_smul]

end Levels
