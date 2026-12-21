import Levels.TwoTerms
import Levels.Distribution

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem size_zero (w : Word) : size w = 0 ↔ w = [] := by
  cases w with
  | nil => simp
  | cons j v => rw [size_cons]; simp

theorem zero_atom (e h : ℕ) :
    limitLaw e h (fun j => j = 0) = aInf (t (e+2*h)) * A (t e) h := by
  rw [← pre_nil,← post_nil]
  change _ = (pair e h).w ([],[])
  rw [← Mass.point]
  exact Mass.congr _ fun z _ => by
    simp [extra,size_zero,Prod.ext_iff]

theorem zero_pos (e h : ℕ) : 0 < limitLaw e h (fun j => j = 0) := by
  rw [zero_atom]
  exact mul_pos (aInf_pos (tvalid _)) (Apos (tvalid _).lt _)

theorem bulk (e h : ℕ) :
    Tendsto (fun b : ℕ => limitLaw e h (fun i => i < 2*(b+1))) atTop (𝓝 1) := by
  have ht := (pair e h).cdf_add (fun z => size z.1 + size z.2)
  simpa only [limitLaw,extra,Nat.mul_lt_mul_left (by decide : 0 < 2)] using ht

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem sharp_variation :
    Tendsto (fun b => tv e h b / t (e+2*h)^b) atTop
      (𝓝 (second (e+2*h) / mainC (e+2*h))) := by
  have hu := leading_scaled he hh
  have hl := hu.mul (bulk e h)
  rw [mul_one] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro b
    dsimp only
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (tv_lower he hh (B := fun i => i < 2*(b+1))
      (fun _ h => h)) (pow_pos (tpos _) _).le
  · exact fun b => div_le_div_of_nonneg_right (tv_upper he hh b) (pow_pos (tpos _) _).le

theorem tv_all_lower (b : ℕ) :
    entrance (e+2*h+2) * t (e+2*h) / mainC (e+2*h) *
    limitLaw e h (fun i => i = 0) * t (e+2*h)^b ≤ tv e h b := by
  apply le_trans _ (tv_lower he hh (B := fun i => i = 0) (fun _ hi => by omega))
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (zero_pos e h).le
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (mainC_pos _) (mul_pos (mainC_pos _) (pow_pos (qpos _) _))]
  have hd := deficit_lower he hh b
  rw [rate] at hd
  linarith only [mul_le_mul_of_nonneg_right hd (mainC_pos (e+2*h)).le]

theorem tv_all_upper (b : ℕ) :
    tv e h b ≤ budget (e+2*h) / mainC (e+2*h) * t (e+2*h)^b := by
  refine (tv_upper he hh b).trans ?_
  have ha := (neg_le_abs _).trans (deep_estimate he hh b)
  rw [neg_sub, rate] at ha
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos (mainC_pos _) (pow_pos (qpos _) _))
    (mainC_pos _),discrepancy]
  linarith only [mul_le_mul_of_nonneg_right ha (mainC_pos (e+2*h)).le]

end Levels.Path
