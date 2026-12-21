import Levels.Frames

noncomputable section

open Finset

namespace Levels.Mat

theorem grass_product {n k : ℕ} (h : k ≤ n) :
    grass n k = ∏ i ∈ range k, ((2:ℝ)^n-2^i)/(2^k-2^i) := by
  rw [frames_ratio h,frames,frames,prod_div_distrib]

theorem grass_ge {n k : ℕ} (h : k ≤ n) : 1 ≤ grass n k := by
  rw [grass_product h]
  calc
    (1:ℝ) = ∏ _ ∈ range k, (1:ℝ) := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => zero_le_one)
      intro i hi
      have hp : 0 < (2:ℝ)^k - 2^i := sub_pos.mpr
        (pow_lt_pow_right₀ (by norm_num) (mem_range.mp hi))
      exact (one_le_div hp).mpr (sub_le_sub_left_or_right_aux (pow_le_pow_right₀ (by norm_num) h))
where
  sub_le_sub_left_or_right_aux {a b c : ℝ} (he : a ≤ b) : a - c ≤ b - c := by linarith


theorem ratio_bound (n k : ℕ) : gprod n / (gprod k*gprod (n-k)) ≤ 4 := by
  rw [div_le_iff₀ (mul_pos (gpos _) (gpos _))]
  have hh := ganti (Nat.sub_le n k)
  nlinarith [mul_nonneg (sub_nonneg.mpr (glower k).le) (gpos (n-k)).le]

theorem grass_le (n k : ℕ) : grass n k ≤ 4 * 2^(k*(n-k)) := by
  rw [grass,mul_div_assoc,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (ratio_bound n k) (by positivity)

theorem q_add (k l : ℕ) : 2^(k*l) * q (k+l) = q k * q l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,qstep (k+l),qstep l,Nat.mul_succ,pow_add,pow_add x]
    have h : (2:ℝ)^k * x^k = 1 := by rw [← mul_pow]; norm_num [x]
    calc
      _ = (2^(k*l) * q (k+l)) * ((2:ℝ)^k*x^k) * x^l := by ring
      _ = _ := by rw [ih,h]; ring

end Levels.Mat
