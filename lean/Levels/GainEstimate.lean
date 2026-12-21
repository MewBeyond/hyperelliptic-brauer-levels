import Levels.NextLevel
import Levels.Variation

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def second (s : ℕ) := gain s * mainC (s+2) / (q s - q (s+2))

theorem second_pos {s : ℕ} (hs : 2 ≤ s) : 0 < second s :=
  div_pos (mul_pos (gain_pos hs) (mainC_pos _)) (sub_pos.mpr (gap _))

theorem second_mul (s : ℕ) : second s * (q s - q (s+2)) = gain s * mainC (s+2) := by
  rw [second,div_mul_cancel₀ _ (sub_pos.mpr (gap s)).ne']

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem deficit_lower (b : ℕ) :
    entrance (e+2*h+2) * t (e+2*h) * q (e+2*h+2)^b ≤ discrepancy e h b := by
  apply le_of_mul_le_mul_left _ (qpos (e+2*h))
  have hl := gain_floor he hh b
  have hu := signed he hh (b+1)
  rw [pow_succ] at hl hu
  rw [← q_ratio]
  have hx : ∀ a r B : ℝ, q (e+2*h)*(a*(r/q (e+2*h))*B) = a*B*r := by
    intro a r B
    have hq := qpos (e+2*h)
    field_simp
  rw [hx,discrepancy]
  linarith only [hl,hu]

theorem atom_err (b : ℕ) :
    mainC (e+2*h) * q (e+2*h)^b - atom e h b =
      q (e+2*h)^b * missed (e+2*h) b := by
  rw [atom_eq he hh,← sub_eq_of_eq_add
    (show mainC (e+2*h) = missed (e+2*h) b + mainC (e+2*h) * prefixCDF (e+2*h) b
      by rw [add_comm (missed _ _)]; exact (hit_split _ _).symm)]
  ring

theorem gain_estimate (b : ℕ) :
    |(deep e h (b+1) - q (e+2*h)*deep e h b) -
      gain (e+2*h)*mainC (e+2*h+2)*q (e+2*h+2)^b| ≤
        budget (e+2*h+2) * q (e+2*h+4)^b := by
  have hu := gain_le he h
  have hl := gain_pos (level (e := e) hh)
  have hd := sum_error he (Nat.succ_pos h) b
  have ha := atom_err he (Nat.succ_pos h) b
  rw [level_step] at hd ha
  rw [increment he hh]
  have h₁ := mixed_ge he hh b (show h ≤ h+2 by omega)
  have h₂ := mixed_le e h b (h+2)
  have h₃ := mul_nonneg (deep_nn e (h+2) b) (qpos (e+2*h)).le
  have h₄ := mul_nonneg (pow_pos (qpos (e+2*h+2)) b).le (missed_nn (e+2*h+2) b)
  refine le_trans ?_ hd
  rw [mul_assoc (gain _),← sub_add_cancel (mainC (e+2*h+2) * q (e+2*h+2)^b) (atom e (h+1) b),ha]
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,
    mul_nonneg hl.le h₄,mul_le_of_le_one_left h₄ hu]

end Levels.Path
