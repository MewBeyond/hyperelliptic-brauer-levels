import Levels.WideSample

noncomputable section

open Finset

namespace Levels

open Mat Path Filter Topology Asymptotics

def WideWindow (e : ℕ) (h b : ℝ → ℕ) :=
  Tendsto h atTop atTop ∧ (fun H => (((e+2*h H)^2*(b H+1) : ℕ) : ℝ)) =o[atTop] scale

theorem choose_square (n : ℕ) : n.choose 2+n ≤ n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right]
    nlinarith

theorem wide_exponent (e h b : ℕ) : x^((e+2*h)^2*(b+1)) ≤ q (e+2*h)^(b+1)*Q^h := by
  rw [q,← xpow_two,← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one xpos.le xlt.le
  have hu := Nat.mul_le_mul_right (b+1) (choose_square (e+2*h))
  rw [Nat.add_mul] at hu
  exact le_trans (Nat.add_le_add_left (by nlinarith : 2*h ≤ (e+2*h)*(b+1)) _) hu

namespace WideWindow

variable {e : ℕ} {h b : ℝ → ℕ} {c : ℝ} (hw : WideWindow e h b)
include hw

theorem horizon : Window (fun H => (e+2*h H)^2*(b H+1)) := by
  refine ⟨tendsto_atTop.2 fun k => ?_,hw.2⟩
  filter_upwards [hw.1.eventually (eventually_ge_atTop k)] with H hH
  refine le_trans (b := (e+2*h H)^2) ?_ ?_
  · have hu := choose_square (e+2*h H)
    omega
  · simpa using Nat.mul_le_mul_left ((e+2*h H)^2) (show 1 ≤ b H + 1 by omega)

theorem vanishes : Tendsto (fun H => Q^(h H)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one Qpos.le Qlt).comp hw.1

theorem error (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun H => (d*eta c H/q (e+2*h H)^(b H+1)) / Q^(h H)) atTop (𝓝 0) := by
  refine squeeze_zero (fun H => div_nonneg
    (div_nonneg (mul_pos hd (eta_pos c H)).le (pow_pos (qpos _) _).le) (Qpow _).le)
    (fun H => ?_) (hw.horizon.error hc xpos d)
  rw [← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (mul_pos hd (eta_pos _ _)).le (xpow _) (wide_exponent _ _ _)

theorem negligible (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun H => d*eta c H/q (e+2*h H)^(b H+1)) atTop (𝓝 0) := by
  simpa only [mul_zero,div_mul_cancel₀ _ (Qpow _).ne'] using (hw.error hc hd).mul hw.vanishes

end WideWindow

end Levels
