import Levels.Augmentation

noncomputable section

open Finset

namespace Levels.Roots

def weil (g : ℕ) : Forms (Point g) := LinearMap.mk₂ Bit
  (fun x y => ∑ i, x.val i * y.val i)
  (by intros; simp [add_mul, sum_add_distrib])
  (by intros; simp [mul_assoc, mul_sum])
  (by intros; simp [mul_add, sum_add_distrib])
  (by intros; simp [mul_sum, mul_left_comm])

variable {g : ℕ}

theorem weil_alt (g : ℕ) : Alt (weil g) := by
  have hs : ∀ (x : Bit), x * x = x := by decide
  intro x
  change ∑ i, x.val i * x.val i = 0
  simp only [hs, zeroSum]

@[simp] theorem weil_atom (x : Point g) (i : Letter g) : weil g x (atom i) = x.val i := by
  change ∑ j, x.val j * (atom i).val j = x.val i
  simp [mul_add, sum_add_distrib, zeroSum]

theorem weil_injective (g : ℕ) : Function.Injective (weil g) := by
  intro x y h
  ext i
  rw [← weil_atom x, ← weil_atom y, h]

theorem rank_weil (g : ℕ) :
    Module.finrank Bit (LinearMap.range (weil g)) = 2*g := by
  rw [LinearMap.finrank_range_of_inj (weil_injective g), dim_aug]

theorem atom_pair {i j : Letter g} (h : i ≠ j) : weil g (atom i) (atom j) = 1 := by
  simp [h.symm]

end Levels.Roots
