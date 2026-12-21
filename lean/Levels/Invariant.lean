import Levels.SwapRank

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ} {B : Forms (Point g)}

theorem same_row (hg : 2 ≤ g) (hb : Alt B) (h : InvariantCoset B)
    (i j k : Letter g) (hij : i ≠ j) (hik : i ≠ k) :
    B (atom i) (atom j) = B (atom i) (atom k) := by
  have hx := swap_fix hg hb h j k (atom i) (atom j)
  simpa only [move_atom, Equiv.swap_apply_of_ne_of_ne hij hik,
    Equiv.swap_apply_left] using hx.symm

theorem off_diagonal (hg : 2 ≤ g) (hb : Alt B) (h : InvariantCoset B)
    (i j a b : Letter g) (hij : i ≠ j) (hab : a ≠ b) :
    B (atom i) (atom j) = B (atom a) (atom b) := by
  by_cases hi : i = a
  · subst a; exact same_row hg hb h i j b hij hab
  exact (same_row hg hb h i j a hij hi).trans
    ((hb.flip (atom i) (atom a)).trans (same_row hg hb h a i b (Ne.symm hi) hab))

theorem ext_atom {C : Forms (Point g)}
    (h : ∀ i j, B (atom i) (atom j) = C (atom i) (atom j)) : B = C := by
  have eq : ∀ i, B (atom i) = C (atom i) := by
    intro i
    ext y
    rw [← expand y]
    simp only [map_sum, map_smul, h]
  ext x
  rw [← expand x]
  simp only [map_sum, map_smul, eq]

/-- Lifting an invariant class forces its representative onto the Weil line. -/
theorem invariant_zero (hg : 2 ≤ g) (hb : Alt B) (h : InvariantCoset B) :
    ∃ c : Bit, B = c • weil g := by
  let a : Letter g := ⟨1, by omega⟩
  have ha : (0 : Letter g) ≠ a := by
    intro heq
    exact Nat.zero_ne_one (congrArg Fin.val heq)
  refine ⟨B (atom 0) (atom a), ext_atom ?_⟩
  intro i j
  by_cases hij : i = j
  · subst i
    rw [hb, LinearMap.smul_apply, LinearMap.smul_apply, weil_alt g, smul_zero]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, atom_pair hij, smul_eq_mul, mul_one]
  exact off_diagonal hg hb h i j 0 a hij ha

end Levels.Roots
