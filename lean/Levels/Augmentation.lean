import Levels.Binary

noncomputable section

open Finset

namespace Levels.Roots

abbrev Letter (g : ℕ) := Fin (2*g+1)

def total (g : ℕ) : Vect (Letter g) →ₗ[Bit] Bit where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

abbrev Aug (g : ℕ) := LinearMap.ker (total g)
abbrev Point (g : ℕ) := ↥(Aug g)

variable {g : ℕ}

theorem zeroSum (x : Point g) : ∑ i, x.val i = 0 := x.property

theorem dim_aug (g : ℕ) : Module.finrank Bit (Point g) = 2*g := by
  have sur : Function.Surjective (total g) := by
    intro y
    refine ⟨Pi.single 0 y, ?_⟩
    change ∑ i, (Pi.single (M := fun _ : Letter g => Bit) 0 y) i = y
    simp [Pi.single_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (K := Bit) (V := Vect (Letter g)) (V₂ := Bit) (total g)
  rw [LinearMap.range_eq_top.mpr sur] at h
  simp only [Vect, Letter, finrank_top, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at h
  change Module.finrank Bit ↥(LinearMap.ker (total g)) = 2*g
  exact Nat.add_left_cancel (h.trans (Nat.add_comm _ _))

theorem oddMany (x : Bit) (g : ℕ) : ∑ _ : Letter g, x = x := by
  simp only [sum_const, card_univ, Letter, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show (2 : Bit) = 0 by decide, zero_mul, zero_add, one_mul]

def proj (g : ℕ) : Vect (Letter g) →ₗ[Bit] Point g where
  toFun x := ⟨fun i => x i + total g x, by
    change ∑ i, (x i + total g x) = 0
    rw [sum_add_distrib, oddMany]
    exact bitPair (total g x)⟩
  map_add' x y := by
    ext i
    change (x i + y i) + total g (x + y) = x i + total g x + (y i + total g y)
    rw [map_add]
    abel
  map_smul' a x := by
    ext i
    change a * x i + total g (a • x) = a * (x i + total g x)
    rw [map_smul, smul_eq_mul, mul_add]

@[simp] theorem proj_point (x : Point g) : proj g x.val = x := by
  ext i
  change x.val i + ∑ j, x.val j = x.val i
  rw [zeroSum, add_zero]

def atom (i : Letter g) : Point g := proj g (Pi.single i 1)

@[simp] theorem atom_apply (i j : Letter g) :
    (atom i).val j = (if j = i then 1 else 0) + 1 := by
  change (Pi.single i (1 : Bit) : Vect (Letter g)) j + ∑ k, (Pi.single i (1 : Bit) : Vect (Letter g)) k = _
  simp [Pi.single_apply]

theorem expand (x : Point g) : ∑ i, x.val i • atom i = x := by
  unfold atom
  simp only [← map_smul, ← map_sum]
  have hh : ∑ i, x.val i • (Pi.single i (1 : Bit) : Vect (Letter g)) = x.val := by
    funext j
    simp [sum_apply, Pi.single_apply]
  rw [hh, proj_point]

end Levels.Roots
