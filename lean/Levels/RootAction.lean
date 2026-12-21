import Levels.Augmentation

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ}

def move (σ : Equiv.Perm (Letter g)) : Point g →ₗ[Bit] Point g where
  toFun x := ⟨fun i => x.val (σ.symm i), by
    change ∑ i, x.val (σ.symm i) = 0
    rw [Equiv.sum_comp, zeroSum]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem move_apply (σ : Equiv.Perm (Letter g)) (x : Point g) (i : Letter g) :
    (move σ x).val i = x.val (σ.symm i) := rfl

theorem move_project (σ : Equiv.Perm (Letter g)) (x : Vect (Letter g)) :
    move σ (proj g x) = proj g (fun i => x (σ.symm i)) := by
  ext i
  change x (σ.symm i) + (∑ j, x j) = x (σ.symm i) + (∑ j, x (σ.symm j))
  rw [Equiv.sum_comp]

@[simp] theorem move_atom (σ : Equiv.Perm (Letter g)) (i : Letter g) :
    move σ (atom i) = atom (σ i) := by
  ext j
  simp [Equiv.symm_apply_eq]

def gap (i j : Letter g) : Point g →ₗ[Bit] Bit where
  toFun x := x.val i + x.val j
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [mul_add]

theorem swap_expand (i j : Letter g) (x : Point g) :
    move (Equiv.swap i j) x = x + gap i j x • (atom i + atom j) := by
  ext l
  by_cases hij : i = j
  · subst j; simp
  by_cases hi : l = i
  · subst l
    simp [gap, hij, ← add_assoc]
  by_cases hj : l = j
  · subst l
    simp [gap, hi]
    rw [add_comm (x.val i), ← add_assoc, bitPair, zero_add]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

end Levels.Roots
