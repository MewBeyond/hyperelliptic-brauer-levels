import Levels.Gaussian
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset

namespace Levels.Mat

theorem block_succ (u : ℝ) (j : ℕ) :
    blockWeight u (j+1) = blockWeight u j * (u * Q^(2*j)) := by
  unfold blockWeight
  have he : (j+1)*(j+1-1) = j*(j-1)+2*j := by
    cases j with
    | zero => decide
    | succ j => rw [Nat.add_sub_cancel,Nat.add_sub_cancel]; ring
  rw [he,pow_add,pow_succ]
  ring

theorem block_shift {d j : ℕ} (h : j ≤ d) (u : ℝ) :
    Q^(d-j)*blockWeight u (j+1) = u * Q^d * blockWeight (u*Q) j := by
  have he : blockWeight (u*Q) j = Q^j * blockWeight u j := by
    rw [blockWeight,blockWeight,mul_pow]
    ring
  rw [he,block_succ]
  have ht : Q^(d-j)*Q^(2*j) = Q^d * Q^j := by
    rw [← pow_add,← pow_add,show d-j+2*j=d+j by omega]
  linear_combination u * blockWeight u j * ht

theorem term_step {d j : ℕ} (h : j ≤ d) (u : ℝ) :
    term u (d+1) (j+1) = term u d (j+1) + (u*Q^d/(1-u)) * term (u*Q) d j := by
  unfold term
  rw [gaussian_step h,add_mul,add_div,Astart]
  congr 1
  rw [mul_comm (Q^(d-j)),mul_assoc,block_shift h,div_eq_mul_inv,mul_inv]
  simp only [div_eq_mul_inv]
  ring

def series (u : ℝ) (d : ℕ) := ∑ j ∈ range (d+1), term u d j

theorem series_step (d : ℕ) (u : ℝ) :
    series u (d+1) = series u d + (u*Q^d/(1-u)) * series (u*Q) d := by
  unfold series
  rw [sum_range_succ']
  have hs := sum_congr (s₁ := range (d+1)) rfl
    (fun j hj => term_step (d := d) (Nat.le_of_lt_succ (mem_range.mp hj)) u)
  rw [hs,sum_add_distrib,← mul_sum,term_zero]
  have he : (∑ j ∈ range (d+1),term u d (j+1)) + 1 =
      ∑ j ∈ range (d+1), term u d j := by
    simpa only [sum_range_succ (term u d) (d+1),term_out (Nat.lt_succ_self d),
        term_zero, add_zero] using (sum_range_succ' (term u d) (d+1)).symm
  linarith

theorem partition_identity {u : ℝ} (hu : Admissible u) (d : ℕ) :
    series u d = 1 / A u d := by
  induction d generalizing u with
  | zero => simp [series]
  | succ d ih =>
    rw [series_step,ih hu,ih hu.shift]
    have h1 := Apos hu.lt d
    have h2 := Apos hu.shift.lt d
    have h3 := sub_pos.mpr hu.lt
    have h4 := Apos hu.lt (d+1)
    have ht : (1-u)*A (u*Q) d = A u (d+1) := (Astart _ _).symm
    rw [div_mul_div_comm,ht,mul_one]
    field_simp
    rw [Astep]
    ring

end Levels.Mat
