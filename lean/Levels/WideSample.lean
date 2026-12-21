import Levels.TwoMargins
import Levels.Wide

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

theorem transfer_cost {δ : ℝ} (hd : 0 ≤ δ) (s b : ℕ) :
    2*δ/(entrance s*q s^b)+δ ≤ 9*δ/q s^(b+1) := by
  have hu : q s^(b+1) ≤ 1 := pow_le_one₀ (qpos s).le (qle s)
  have hp := pow_pos (qpos s) (b+1)
  refine le_trans (add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ 2*δ by positivity)
    (div_pos hp (by norm_num)) (pow_floor s b)) δ) ?_
  field_simp
  linarith [mul_le_of_le_one_left hd hu]

variable {α : Type} {g e : ℕ} {S : Batch g} {δ : ℝ}
    (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
    {h : ℕ} (hh : 0 < h)
include hg ha hs hh

theorem width_probability (b : ℕ) :
    |dInf * S.deepProb h b / q (e+2*h)^(b+1) - (1-x^(e+2*h))| ≤
      δ/q (e+2*h)^(b+1)+2*(x^(e+2*h))^2 := by
  refine (abs_sub_le _ (dInf * deep e h b / q (e+2*h)^(b+1)) _).trans
    (add_le_add ?_ (wide_model hs.parity hh b))
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (pow_pos (qpos _) _),abs_of_pos dInf_pos]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) dInf_le).trans (deep_transfer hg ha hs h b))
    (pow_pos (qpos _) _).le

theorem width_positive {b : ℕ} (hδ : δ/q (e+2*h)^(b+1) < 1/4) :
    0 < S.deepProb h b := by
  rw [div_lt_iff₀ (pow_pos (qpos _) _)] at hδ
  linarith [(abs_le.mp (deep_transfer hg ha hs h b)).1,wide_floor hs.parity hh b]

theorem residual_estimate {b : ℕ} (hp : 0 < S.deepProb h b)
    {f : Record → α} (hf : ReadsZero e f) :
    |S.residualTV h b f - leadingWide e * Q^h| ≤
      9*δ/q (e+2*h)^(b+1) + 3*(Q^h)^2 := by
  refine (abs_sub_le _ (projectedTV e h b f) _).trans (add_le_add ?_
    (marginal_expansion hs.parity hh hf b))
  exact (compare_projected hg ha hs hh hp f).trans (transfer_cost hs.nn _ _)

end Levels.Batch
