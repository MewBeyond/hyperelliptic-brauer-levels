import Levels.DelaySample

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c D : ℝ}
  (hg : 2 ≤ g) (ha : F.Arithmetic) (hs : F.Smith e c D)

variable {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b)
include hg ha hs hh hb

theorem delay_sharp :
    Tendsto (fun H => (F.sample H).delayTV e hh (b H) / t (e+2*h)^(b H))
      atTop (𝓝 (second (e+2*h) * (q (e+2*h) - q (e+2*h+2)) / mainC (e+2*h))) := by
  apply ((run_sharp hs.parity hh).comp hb.1).congr_dist
  have ht := (hb.error hs.1 (qpos (e+2*h+2)) D).const_mul (2 / entrance (e+2*h))
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hs.2.2,eventually_positive hg ha hs hh hb] with H hS hp
  rw [dist_comm,Real.dist_eq]
  dsimp only [Function.comp_apply]
  rw [← sub_div,abs_div,abs_of_pos (pow_pos (tpos _) _)]
  have hu := Batch.delay_compare hg (ha.on_sample H) hS hh hp
  apply le_trans (b := 2*(D*eta c H)/(entrance (e+2*h)*q (e+2*h)^(b H)) / t (e+2*h)^(b H))
  · exact div_le_div_of_nonneg_right hu (pow_pos (tpos _) _).le
  · apply le_of_eq
    rw [rate]
    simp only [div_eq_mul_inv,mul_inv]
    ring

end Levels.Family
