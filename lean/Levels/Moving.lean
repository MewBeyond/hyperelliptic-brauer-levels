import Levels.Family

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c D : ℝ}
  (hg : 2 ≤ g) (ha : F.Arithmetic) (hs : F.Smith e c D)

include hg ha hs

theorem full_sequence :
    ∀ᶠ H in atTop, variation (F.sample H).readout (target e) ≤ D * eta c H :=
  hs.2.2.mono fun H h => Batch.joint_law hg (ha.on_sample H) h

theorem uniform :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b,
      |(F.sample H).deepProb h b - mainC (e+2*h) * q (e+2*h)^b| ≤
        D * eta c H + budget (e+2*h) * q (e+2*h+2)^b :=
  hs.2.2.mono fun H hS _ hh b => Batch.probability hg (ha.on_sample H) hS hh b

theorem uniform_two :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b,
      |(mainC (e+2*h)*q (e+2*h)^b - (F.sample H).deepProb h b) -
        second (e+2*h)*q (e+2*h+2)^b| ≤
      D * eta c H + secondaryError (e+2*h)*q (e+2*h+4)^b :=
  hs.2.2.mono fun H hS _ hh b => Batch.next_term hg (ha.on_sample H) hS hh b

theorem uniform_conditional :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b, 0 < (F.sample H).deepProb h b →
      (F.sample H).condTV e h b ≤
        2*(D*eta c H)/(entrance (e+2*h)*q (e+2*h)^b) +
        2*budget (e+2*h)/entrance (e+2*h)*t (e+2*h)^b :=
  hs.2.2.mono fun H hS _ hh _ hp => Batch.conditional hg (ha.on_sample H) hS hh hp

theorem uniform_low :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b (B : ℕ → Prop), (∀ i, B i → i < 2*(b+1)) →
      |(F.sample H).jointProb h b B - mainC (e+2*h)*q (e+2*h)^b*limitLaw e h B| ≤
        D * eta c H :=
  hs.2.2.mono fun H hS _ hh _ _ hB => Batch.low_order hg (ha.on_sample H) hS hh hB

theorem uniform_period :
    ∀ᶠ H in atTop, ∀ a, 0 < a → ∀ b,
      |(F.sample H).anyPeriod a b - mainC (e+2)*q (e+2)^(b+a-1)| ≤
        D * eta c H + budget (e+2)*q (e+4)^(b+a-1) :=
  hs.2.2.mono fun H hS _ ha' b => Batch.period_probability hg (ha.on_sample H) hS ha' b

variable {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b)
include hh hb

theorem eventually_positive :
    ∀ᶠ H in atTop, 0 < (F.sample H).deepProb h (b H) := by
  have ht := (hb.error hs.1 (qpos (e+2*h)) D).eventually_lt_const
    (half_pos (entrance_pos (e+2*h)))
  filter_upwards [hs.2.2,ht] with H hS hH
  apply Batch.positive hg (ha.on_sample H) hS hh
  rw [div_lt_iff₀ (pow_pos (qpos _) _)] at hH
  exact hH.le.trans_eq (by ring)

theorem relative_asymptotic :
    Tendsto (fun H => (F.sample H).deepProb h (b H) / q (e+2*h)^(b H)) atTop
      (𝓝 (mainC (e+2*h))) := by
  apply ((normalized_limit hs.parity hh).comp hb.1).congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (hb.error hs.1 (qpos (e+2*h)) D)
  filter_upwards [hs.2.2] with H hS
  dsimp only [Function.comp_apply]
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (pow_pos (qpos _) _),abs_sub_comm]
  exact div_le_div_of_nonneg_right (Batch.deep_transfer hg (ha.on_sample H) hS h (b H))
    (pow_pos (qpos _) _).le

end Levels.Family
