import Levels.Orders

noncomputable section

open Finset

namespace Levels

variable {Γ : Type} [Group Γ]

theorem finite_character (f : Γ → ℤ) (h : ∀ a b, f (a*b) = f a + f b)
    (hf : (Set.range f).Finite) : f = 0 := by
  funext a
  by_contra ha
  have hh : ∀ k : ℕ, f (a ^ k) = (k : ℤ) * f a := by
    intro k
    induction k with
    | zero =>
      have hz := h 1 1
      simp at hz
      simpa using hz
    | succ k ih =>
      rw [pow_succ, h, ih, Nat.cast_succ, add_mul, one_mul]
  let t : ℕ → Set.range f := fun k => ⟨_, a ^ k, rfl⟩
  have ht : Function.Injective t := by
    intro j k hj
    have eq : f (a ^ j) = f (a ^ k) := congrArg Subtype.val hj
    rw [hh, hh] at eq
    exact Int.ofNat_injective (mul_right_cancel₀ ha eq)
  letI : Finite (Set.range f) := hf
  letI := Finite.of_injective t ht
  exact not_finite ℕ

end Levels
