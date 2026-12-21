import Levels.Half
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Finset

namespace Levels

open scoped Classical

open Filter Topology Asymptotics

def scale (H : ℝ) := Real.sqrt (Real.log (Real.log (Real.log H)))
def eta (c H : ℝ) := Real.exp (-c * scale H)
def Window (b : ℝ → ℕ) := Tendsto b atTop atTop ∧
    (fun H => (b H : ℝ)) =o[atTop] scale

theorem scale_top : Tendsto scale atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  apply tendsto_atTop.2
  intro a
  filter_upwards [ht.eventually (eventually_ge_atTop (a^2))] with x hx
  unfold scale
  exact Real.le_sqrt_of_sq_le hx

theorem eta_pos (c H : ℝ) : 0 < eta c H := Real.exp_pos _

theorem eta_zero {c : ℝ} (hc : 0 < c) : Tendsto (eta c) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (scale_top.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

theorem Window.ratio {c : ℝ} (hc : 0 < c) {b : ℝ → ℕ} (hb : Window b)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun H => eta c H / u^(b H)) atTop (𝓝 0) := by
  have ht := (hb.2.tendsto_div_nhds_zero.mul_const (Real.log u)).const_sub (-c)
  rw [zero_mul,sub_zero] at ht
  have hx := scale_top.atTop_mul_neg (neg_lt_zero.mpr hc) ht
  refine (Real.tendsto_exp_atBot.comp hx).congr' ?_
  filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with H hH
  change Real.exp (scale H * (-c - ((b H : ℝ)/scale H) * Real.log u)) = _
  rw [show scale H * (-c - ((b H : ℝ)/scale H)*Real.log u) =
      -c*scale H - (b H : ℝ)*Real.log u by field_simp,
    Real.exp_sub,Real.exp_nat_mul,Real.exp_log hu]
  rfl

theorem Window.error {c : ℝ} (hc : 0 < c) {b : ℝ → ℕ} (hb : Window b)
    {u : ℝ} (hu : 0 < u) (D : ℝ) :
    Tendsto (fun H => D * eta c H / u^(b H)) atTop (𝓝 0) := by
  simpa only [mul_zero,← mul_div_assoc] using (hb.ratio hc hu).const_mul D

end Levels
