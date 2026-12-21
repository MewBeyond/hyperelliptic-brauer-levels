import Levels.Products
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset

namespace Levels.Mat

def frames (n k : ℕ) := ∏ i ∈ range k, ((2:ℝ)^n-2^i)

def grass (n k : ℕ) : ℝ := 2^(k*(n-k)) * gprod n / (gprod k * gprod (n-k))

theorem frames_pos {n k : ℕ} (h : k ≤ n) : 0 < frames n k :=
  prod_pos fun i hi => sub_pos.mpr (pow_lt_pow_right₀ (by norm_num)
    ((mem_range.mp hi).trans_le h))

theorem frames_factor {n k : ℕ} (h : k ≤ n) :
    frames n k * gprod (n-k) = (2:ℝ)^(n*k) * gprod n := by
  induction k with
  | zero => simp [frames]
  | succ k ih =>
    have he := ih (by omega)
    have hh : (2:ℝ)^n-2^k = 2^n * (1-x^(n-k)) := by
      rw [x,one_div,inv_pow,mul_sub,mul_one,← div_eq_mul_inv]
      rw [show (2:ℝ)^n / 2^(n-k) = 2^k by
        rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le (by omega)]]
    have hstep : frames n (k+1) = frames n k * (2^n-2^k) := prod_range_succ _ _
    rw [hstep,hh]
    rw [show n-k = n-(k+1)+1 by omega,gstep] at he
    rw [show n-k = n-(k+1)+1 by omega]
    rw [Nat.mul_succ,pow_add]
    linear_combination (2:ℝ)^n * he

theorem frames_ratio {n k : ℕ} (h : k ≤ n) : grass n k = frames n k / frames k k := by
  have h1 := frames_factor h
  have h2 := frames_factor (le_refl k)
  rw [Nat.sub_self,gzero,mul_one] at h2
  have he : (2:ℝ)^(n*k) = 2^(k*(n-k))*2^(k*k) := by
    rw [← pow_add,← Nat.left_distrib,Nat.sub_add_cancel h,mul_comm]
  rw [he] at h1
  rw [grass,h2]
  have hg := gpos k
  have hj := gpos (n-k)
  field_simp
  linarith

end Levels.Mat
