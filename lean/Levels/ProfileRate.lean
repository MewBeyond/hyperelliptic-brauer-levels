import Levels.WholeLaw

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def emptyTop (b : ℕ) (p : Profile) : Prop := p.top b = 0

theorem left_atom (e h b : ℕ) :
    bothMass e h b (emptyTop b) = atom e h b := by
  apply (pre e).congr
  intro w _
  simp only [emptyTop,view,trim,width_word]
  omega

theorem left_cdf (e h b : ℕ) :
    independent e h (emptyTop b) = prefixCDF (e+2*h) b := by
  rw [prefixCDF,← Mass.left (pre (e+2*h)) (post e h) (fun p => p.length ≤ b)]
  apply (pair e h).congr
  intro z _
  simp only [emptyTop,ideal]
  have hp := index_pos z.1 b
  omega

theorem left_limit (s : ℕ) : Tendsto (prefixCDF s) atTop (𝓝 1) := by
  unfold prefixCDF
  simpa only [Nat.lt_succ_iff] using (pre s).cdf_add List.length

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem full_lower (b : ℕ) :
    discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) * prefixCDF (e+2*h) b ≤
      fullTV e h b := by
  have hp := deep_pos he hh b
  have hd := signed he hh b
  apply le_trans _ (le_variation (profile_distance he hh b) (emptyTop b))
  apply le_trans _ (le_abs_self _)
  rw [conditioned,left_atom,left_cdf,atom_eq he hh,div_sub' hp.ne',
    ← sub_mul,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hd)
    ((pre _).nn_prob _)) hp hd

theorem sharp_profile :
    Tendsto (fun b => fullTV e h b / t (e+2*h)^b) atTop
      (𝓝 (second (e+2*h) / mainC (e+2*h))) := by
  have hu := leading_scaled he hh
  have hl := hu.mul (left_limit (e+2*h))
  rw [mul_one] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro b
    dsimp only
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (full_lower he hh b) (pow_pos (tpos _) _).le
  · exact fun b => div_le_div_of_nonneg_right (full_upper he hh b) (pow_pos (tpos _) _).le

theorem profile_upper (b : ℕ) :
    fullTV e h b ≤ budget (e+2*h) / mainC (e+2*h) * t (e+2*h)^b := by
  refine (full_upper he hh b).trans ?_
  have ha := (neg_le_abs _).trans (deep_estimate he hh b)
  rw [neg_sub, rate] at ha
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos (mainC_pos _) (pow_pos (qpos _) _))
    (mainC_pos _),discrepancy]
  linarith only [mul_le_mul_of_nonneg_right ha (mainC_pos (e+2*h)).le]

end Levels.Path
