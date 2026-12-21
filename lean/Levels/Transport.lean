import Levels.Invariant
import Mathlib.GroupTheory.OrderOfElement

noncomputable section

open Finset

namespace Levels

variable {T F : Type} [AddCommGroup T] [Finite F]

/-- The finite permutation representation given by translation. -/
structure Transport (T F : Type) [AddCommGroup T] where
  act : T → Equiv.Perm F
  act_add : ∀ x y, act (x + y) = act x * act y
  act_zero : act 0 = 1

def Divisible (T : Type) [AddCommGroup T] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : T, ∃ y, n • y = x

omit [Finite F] in
theorem Transport.mul_nat (D : Transport T F) (n : ℕ) (x : T) :
    D.act (n • x) = D.act x ^ n := by
  induction n with
  | zero => rw [zero_smul, D.act_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, D.act_add, ih, pow_succ]

theorem Transport.fixed (D : Transport T F) (ht : Divisible T) (x : T) :
    D.act x = 1 := by
  obtain ⟨y, hy⟩ := ht (Nat.card (Equiv.Perm F)) Nat.card_pos x
  rw [← hy, D.mul_nat]
  exact pow_card_eq_one'

abbrev TwoKernel (L : Type) [AddCommGroup L] := {x : L // (2 : ℕ) • x = 0}

variable {L Γ : Type} [AddCommGroup L]

theorem fixed_doubling (action : Γ → L →+ L)
    (h : ∀ z : L, (2 : ℕ) • z = 0 → (∀ a, action a z = z) → z = 0)
    (b : ℕ) (z : L) (hz : (2^b : ℕ) • z = 0) (hfix : ∀ a, action a z = z) :
    z = 0 := by
  induction b generalizing z with
  | zero => simpa using hz
  | succ b ih =>
    apply h z _ hfix
    refine ih (2 • z) ?_ ?_
    · rwa [← mul_smul, ← pow_succ]
    · intro a
      rw [map_nsmul, hfix]

end Levels
