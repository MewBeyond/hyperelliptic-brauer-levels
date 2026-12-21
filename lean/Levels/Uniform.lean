import Levels.RowCount
import Levels.Half

noncomputable section

open Finset

namespace Levels.Mat

/-- Nullity distribution under equal weights on all alternating forms. -/
def law (n j : ℕ) := (tally n j : ℝ) / total n

theorem total_pos (n : ℕ) : 0 < (total n : ℝ) := by
  exact_mod_cast count_forms_pos n

theorem total_next (n : ℕ) : (total (n+1) : ℝ) = total n * (2:ℝ)^n := by
  unfold total
  rw [forms_succ,count_rows]
  push_cast
  rfl

theorem law_nonneg (n j : ℕ) : 0 ≤ law n j :=
  div_nonneg (Nat.cast_nonneg _) (total_pos n).le

theorem good_prob (n j : ℕ) : (good n j : ℝ) / total (n+1) = law n j * x^j := by
  have hh : (good n j : ℝ) * 2^j = tally n j * (2:ℝ)^n := by exact_mod_cast good_count n j
  rw [total_next,law,x,one_div,inv_pow]
  have hn := total_pos n
  field_simp
  linarith

theorem bad_prob (n j : ℕ) : (bad n j : ℝ) / total (n+1) = law n j * (1-x^j) := by
  have h : (good n j : ℝ) + bad n j = tally n j * (2:ℝ)^n := by exact_mod_cast all_pairs n j
  have he : ((good n j : ℝ) + bad n j) / total (n+1) = law n j := by
    rw [h,total_next,law,mul_div_mul_right _ _ (by positivity)]
  rw [add_div,good_prob] at he
  linarith

theorem law_zero (n : ℕ) : law (n+1) 0 = law n 1 * (1-x^1) := by
  rw [← bad_prob,law,step_count]
  simp

theorem law_step (n j : ℕ) : law (n+1) (j+1) =
    law n j * x^j + law n (j+2) * (1-x^(j+2)) := by
  rw [← good_prob,← bad_prob,law,step_count,if_neg (Nat.succ_ne_zero _),
    Nat.add_sub_cancel,Nat.cast_add,add_div]

theorem out {n j : ℕ} (h : n < j) : law n j = 0 := by
  letI : IsEmpty {A : Form n // nullity A = j} :=
    ⟨fun A => h.not_ge (A.property ▸ nullity_le A.val)⟩
  rw [law,tally,number,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

theorem start : law 0 0 = 1 := by
  have h : tally 0 0 = total 0 :=
    number_all (fun A => Nat.eq_zero_of_le_zero (nullity_le A))
  rw [law,h,div_self (total_pos _).ne']

end Levels.Mat
