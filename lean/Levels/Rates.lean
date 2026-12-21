import Levels.Moving

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c D : ℝ}
  (hg : 2 ≤ g) (ha : F.Arithmetic) (hs : F.Smith e c D)
  {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b)
include hg ha hs hh hb

theorem probability_second :
    Tendsto (fun H => (mainC (e+2*h)*q (e+2*h)^(b H) - (F.sample H).deepProb h (b H))
        / q (e+2*h+2)^(b H)) atTop (𝓝 (second (e+2*h))) := by
  apply ((sharp_probability hs.parity hh).comp hb.1).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (hb.error hs.1 (qpos (e+2*h+2)) D)
  filter_upwards [hs.2.2] with H hS
  rw [dist_comm,Real.dist_eq]
  exact Batch.relative_probability hg (ha.on_sample H) hS (h := h) (b H)

theorem conditional_sharp :
    Tendsto (fun H => (F.sample H).condTV e h (b H) / t (e+2*h)^(b H))
      atTop (𝓝 (second (e+2*h) / mainC (e+2*h))) := by
  apply ((sharp_variation hs.parity hh).comp hb.1).congr_dist
  have ht := (hb.error hs.1 (qpos (e+2*h+2)) D).const_mul (2 / entrance (e+2*h))
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hs.2.2,eventually_positive hg ha hs hh hb] with H hS hp
  rw [dist_comm,Real.dist_eq]
  exact Batch.relative_difference hg (ha.on_sample H) hS hh hp

theorem conditional_limit :
    Tendsto (fun H => (F.sample H).condTV e h (b H)) atTop (𝓝 0) := by
  have ht := (conditional_sharp hg ha hs hh hb).mul
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (tpos (e+2*h)).le (tlt _)).comp hb.1)
  simpa only [Function.comp_apply,mul_zero,
    div_mul_cancel₀ _ (pow_pos (tpos (e+2*h)) _).ne'] using ht

theorem rare_witnesses :
    ∀ᶠ H in atTop, ∃ i : (F.sample H).I,
      witnesses ((F.sample H).twist i).D (2*h) (b H) := by
  filter_upwards [hs.2.2,eventually_positive hg ha hs hh hb] with H hS hp
  haveI := hS.finite
  haveI := hS.populated
  exact ((F.sample H).exists_twist _ _).mp hp

theorem conditional_geometric :
    Tendsto (fun H => variation ((F.sample H).condLaw h (b H))
      (Digits.geometricLaw e h)) atTop (𝓝 0) := by
  have ht : limitLaw e h = Digits.geometricLaw e h := funext (Digits.geometric_sum e h)
  rw [← ht]
  exact conditional_limit hg ha hs hh hb

end Levels.Family
