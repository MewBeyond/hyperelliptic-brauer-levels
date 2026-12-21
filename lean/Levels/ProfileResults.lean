import Levels.ProfileSample
import Levels.Rates

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c D : ℝ}
  (hg : 2 ≤ g) (ha : F.Arithmetic) (hs : F.Smith e c D)

include hg ha hs

theorem uniform_profile :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b, 0 < (F.sample H).deepProb h b →
      (F.sample H).profileTV e h b ≤
        2*(D*eta c H)/(entrance (e+2*h)*q (e+2*h)^b) +
        budget (e+2*h)/mainC (e+2*h)*t (e+2*h)^b :=
  hs.2.2.mono fun H hS _ hh _ hp => Batch.profile_upper_bound hg (ha.on_sample H) hS hh hp

theorem uniform_report :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b, 0 < (F.sample H).deepProb h b →
      variation ((F.sample H).conditionalReport h b)
          (fun P => independent e h (P ∘ rebuild h b)) ≤
        2*(D*eta c H)/(entrance (e+2*h)*q (e+2*h)^b) +
        budget (e+2*h)/mainC (e+2*h)*t (e+2*h)^b :=
  hs.2.2.mono fun H hS _ hh _ hp => Batch.output_upper_bound hg (ha.on_sample H) hS hh hp

variable {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b)
include hh hb

theorem profile_sharp :
    Tendsto (fun H => (F.sample H).profileTV e h (b H) / t (e+2*h)^(b H))
      atTop (𝓝 (second (e+2*h) / mainC (e+2*h))) := by
  apply ((sharp_profile hs.parity hh).comp hb.1).congr_dist
  have ht := (hb.error hs.1 (qpos (e+2*h+2)) D).const_mul (2 / entrance (e+2*h))
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hs.2.2,eventually_positive hg ha hs hh hb] with H hS hp
  rw [dist_comm,Real.dist_eq]
  dsimp only [Function.comp_apply]
  rw [← sub_div,abs_div,abs_of_pos (pow_pos (tpos _) _)]
  have hu := Batch.profile_compare hg (ha.on_sample H) hS hh hp
  apply le_trans (b := 2*(D*eta c H)/(entrance (e+2*h)*q (e+2*h)^(b H)) / t (e+2*h)^(b H))
  · exact div_le_div_of_nonneg_right hu (pow_pos (tpos _) _).le
  · apply le_of_eq
    rw [rate]
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem profile_limit :
    Tendsto (fun H => (F.sample H).profileTV e h (b H)) atTop (𝓝 0) := by
  have ht := (profile_sharp hg ha hs hh hb).mul
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (tpos (e+2*h)).le (tlt _)).comp hb.1)
  simpa only [Function.comp_apply,mul_zero,
    div_mul_cancel₀ _ (pow_pos (tpos (e+2*h)) _).ne'] using ht

end Levels.Family
