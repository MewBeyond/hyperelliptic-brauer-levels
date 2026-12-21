import Levels.KernelFormula

noncomputable section

open Finset

namespace Levels.Mat

open scoped Classical

theorem sum_tally (n : ℕ) : ∑ i ∈ range (n+1), tally n i = total n := by
  let f : Form n → Fin (n+1) := fun z => ⟨_, Nat.lt_succ_of_le (nullity_le z)⟩
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at h
  rw [← Fin.sum_univ_eq_sum_range,← show _ = total n from h]
  apply sum_congr rfl
  intro i _
  apply number_congr
  intro A
  exact ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩

theorem sum_law (n : ℕ) : ∑ j ∈ range (n+1), law n j = 1 := by
  simp only [law, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_tally]
  exact mul_inv_cancel₀ (total_pos n).ne'

theorem has_law (n : ℕ) : HasSum (law n) 1 := by
  rw [← sum_law n]
  exact hasSum_sum_of_ne_finset_zero (fun i hi =>
    out (show n < i by have := mt mem_range.mpr hi; omega))

end Levels.Mat
