import Levels.EntranceRate

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem wide_main {s : ℕ} (hs : 2 ≤ s) :
    dInf * mainC s / q s ≤ 1 - x^s + 2*(x^s)^2 := by
  have ht := mul_le_mul_of_nonneg_left (A_remainder hs)
    (div_nonneg (mul_pos dInf_pos (mainC_pos s)).le (qpos s).le)
  rw [mul_one,← mul_assoc,div_mul_eq_mul_div,mul_assoc,← entrance_split,
    entrance_ratio] at ht
  have hl : gInf / gprod s ≤ 1 :=
    (div_le_one (gpos _)).mpr (le_of_tendsto glimit
      ((eventually_ge_atTop s).mono fun _ hk => ganti hk))
  linarith [(g_squeeze s).2,mul_le_mul_of_nonneg_right hl (sq_nonneg (x^s))]

theorem pow_floor (s b : ℕ) : q s^(b+1) / 4 ≤ entrance s*q s^b := by
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (entrance_below s) (pow_pos (qpos s) b).le]

theorem normalize_pow (a : ℝ) (s b : ℕ) :
    dInf * (a * q s^b) / q s^(b+1) = dInf * a / q s := by
  rw [pow_succ',← mul_assoc]
  exact mul_div_mul_right _ _ (pow_pos (qpos _) _).ne'

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem wide_floor (b : ℕ) : q (e+2*h)^(b+1) / 4 ≤ deep e h b :=
  (pow_floor _ _).trans (deep_lower he hh b)

theorem wide_model (b : ℕ) :
    |dInf * deep e h b / q (e+2*h)^(b+1) - (1-x^(e+2*h))| ≤ 2*(x^(e+2*h))^2 := by
  have hl := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (deep_lower he hh b) dInf_pos.le)
    (pow_pos (qpos (e+2*h)) (b+1)).le
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signed he hh b) dInf_pos.le)
    (pow_pos (qpos (e+2*h)) (b+1)).le
  rw [normalize_pow,entrance_ratio] at hl
  rw [normalize_pow] at hu
  rw [abs_le]
  constructor <;> linarith [(g_squeeze (e+2*h)).1,
    wide_main (s := e+2*h) (level hh),sq_nonneg (x^(e+2*h))]

end Levels.Path
