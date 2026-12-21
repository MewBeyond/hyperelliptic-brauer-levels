import Levels.Over

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem rate (s b : ℕ) :
    q (s+2)^b = q s^b * t s^b := by rw [qnext,mul_pow]

theorem ratio (s b : ℕ) :
    q (s+2)^b / q s^b = t s^b := by rw [← div_pow,q_ratio]

theorem tail_constant (s b : ℕ) :
    K s/q s * t s^b * (1-t s)⁻¹ = K s/(q s-q (s+2)) * t s^b := by
  have h : 0 < 1-t s := sub_pos.mpr (tlt _)
  rw [qnext,← mul_one_sub]
  have hq := qpos s
  field_simp

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem missed_bound (b : ℕ) :
    missed (e+2*h) b ≤ K (e+2*h)/(q (e+2*h)-q (e+2*h+2)) * t (e+2*h)^b := by
  let s := e+2*h
  have ha := omit_sum he hh b
  have hb := (hasSum_geometric_of_lt_one (tpos s).le (tlt s)).mul_left
    (K s/q s * t s^b)
  rw [← tail_constant,← ha.tsum_eq,← hb.tsum_eq]
  refine ha.summable.tsum_le_tsum (fun i => ?_) hb.summable
  rw [show b+1+i = b+i+1 by omega]
  have hl := (hit_before (e := e) hh (b+i)).trans (over he hh _)
  refine (div_le_div_of_nonneg_right hl (pow_pos (qpos _) _).le).trans_eq ?_
  change K s * q (s+2)^(b+i) / q s^(b+i+1) = _
  rw [rate,pow_succ,pow_add (t s)]
  have hq := qpos s
  field_simp

theorem scaled_omission (b : ℕ) :
    q (e+2*h)^b * missed (e+2*h) b ≤
      K (e+2*h)/(q (e+2*h)-q (e+2*h+2)) * q (e+2*h+2)^b := by
  refine (mul_le_mul_of_nonneg_left (missed_bound he hh b)
    (pow_pos (qpos _) _).le).trans_eq ?_
  rw [rate]; ring

theorem sum_error (b : ℕ) :
    deep e (h+1) b + q (e+2*h)^b * missed (e+2*h) b ≤
    budget (e+2*h) * q (e+2*h+2)^b := by
  rw [budget,add_mul]
  exact add_le_add (over he hh b) (scaled_omission he hh b)

theorem deep_estimate (b : ℕ) :
    |deep e h b - mainC (e+2*h) * q (e+2*h)^b| ≤
      budget (e+2*h) * q (e+2*h+2)^b := by
  refine le_trans ?_ (sum_error he hh b)
  have hm := mul_nonneg (pow_pos (qpos (e+2*h)) b).le (missed_nn (e+2*h) b)
  rw [first_hit he hh b]
  apply abs_le.mpr
  constructor <;> linarith only [deep_nn e (h+1) b,hm]

theorem normalized_limit :
    Tendsto (fun b => deep e h b / q (e+2*h)^b) atTop (𝓝 (mainC (e+2*h))) := by
  let s := e+2*h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (tpos s).le (tlt s)).const_mul (budget s)
  rw [mul_zero] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) ht)
  rw [Real.dist_eq,div_sub' (pow_pos (qpos _) _).ne',mul_comm (q _^b),
    abs_div,abs_of_pos (pow_pos (qpos _) _)]
  refine (div_le_div_of_nonneg_right (deep_estimate he hh b)
    (pow_pos (qpos _) _).le).trans_eq ?_
  rw [mul_div_assoc,ratio]

end Levels.Path
