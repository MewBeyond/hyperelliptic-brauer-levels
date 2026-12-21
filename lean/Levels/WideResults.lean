import Levels.WideWindow

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

theorem wide_limit {e : ℕ} {h b : ℝ → ℕ} {c d : ℝ} {p : ℝ → ℝ}
    (hw : WideWindow e h b) (hc : 0 < c) (hd : 0 < d) (l a : ℝ)
    (hp : ∀ᶠ H in atTop, |p H - l*Q^(h H)| ≤
      d*eta c H / q (e+2*h H)^(b H+1) + a*(Q^(h H))^2) :
    Tendsto (fun H => p H/Q^(h H)) atTop (𝓝 l) := by
  have hu := (hw.error hc hd).add (hw.vanishes.const_mul a)
  rw [mul_zero,add_zero] at hu
  apply tendsto_const_nhds.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [hp] with H hH
  have hq := Qpow (h H)
  rw [Real.dist_eq,abs_sub_comm,show p H/Q^(h H) - l = (p H-l*Q^(h H))/Q^(h H)
    by rw [sub_div,mul_div_cancel_right₀ _ hq.ne'],abs_div,abs_of_pos hq]
  apply (div_le_div_of_nonneg_right hH hq.le).trans_eq
  rw [add_div,sq,← mul_assoc a,mul_div_cancel_right₀ _ hq.ne']

variable {g e : ℕ} {F : Family g} {c d : ℝ} (hg : 2 ≤ g) (ha : F.Arithmetic)
    (hs : F.Smith e c d) {h b : ℝ → ℕ} (hw : WideWindow e h b)
include hg ha hs hw

theorem wide_positive : ∀ᶠ H in atTop, 0 < (F.sample H).deepProb (h H) (b H) := by
  filter_upwards [hs.2.2,hw.1.eventually (eventually_gt_atTop 0),
    (hw.negligible hs.1 hs.2.1).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)]
    with H hS hH hδ
  exact Batch.width_positive hg (ha.on_sample H) hS hH hδ

theorem wide_probability :
    Tendsto (fun H => (1-dInf*(F.sample H).deepProb (h H) (b H) /
      q (e+2*h H)^(b H+1)) / Q^(h H)) atTop (𝓝 (x^e)) := by
  apply wide_limit (p := fun H => 1-dInf*(F.sample H).deepProb (h H) (b H) /
    q (e+2*h H)^(b H+1)) hw hs.1 hs.2.1 (x^e) (2*(x^e)^2)
  filter_upwards [hs.2.2,hw.1.eventually (eventually_gt_atTop 0)] with H hS hH
  have hu := Batch.width_probability hg (ha.on_sample H) hS hH (b H)
  rw [pow_add x e,xpow_two,mul_pow,← mul_assoc,abs_sub_comm] at hu
  rw [sub_right_comm]
  exact hu

theorem residual_ratio {α : Type} {f : Record → α} (hf : ReadsZero e f) :
    Tendsto (fun H => (F.sample H).residualTV (h H) (b H) f/Q^(h H))
      atTop (𝓝 (leadingWide e)) := by
  apply wide_limit (p := fun H => (F.sample H).residualTV (h H) (b H) f) hw hs.1
    (mul_pos (by norm_num : (0:ℝ) < 9) hs.2.1) (leadingWide e) 3
  filter_upwards [hs.2.2,hw.1.eventually (eventually_gt_atTop 0),wide_positive hg ha hs hw]
    with H hS hH hP
  rw [mul_assoc]
  exact Batch.residual_estimate hg (ha.on_sample H) hS hH hP hf

theorem residual_convergence {α : Type} {f : Record → α} (hf : ReadsZero e f) :
    Tendsto (fun H => (F.sample H).residualTV (h H) (b H) f) atTop (𝓝 0) := by
  simpa only [mul_zero,div_mul_cancel₀ _ (Qpow _).ne'] using
    (residual_ratio hg ha hs hw hf).mul hw.vanishes

end Levels.Family
