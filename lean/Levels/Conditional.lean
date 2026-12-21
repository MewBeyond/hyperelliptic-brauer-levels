import Levels.Excess
import Levels.TiltBound

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem mass_division {F M V N d : ℝ} (hf : 0 < F) (hn : 0 ≤ N) (hu : N ≤ 1)
    (h₁ : |M - V*N| ≤ d) (h₂ : |F - V| ≤ d) : |M/F - N| ≤ 2*d/F := by
  rw [div_sub' hf.ne',abs_div,abs_of_pos hf,div_le_div_iff_of_pos_right hf]
  have hx := mul_le_mul_of_nonneg_right h₂ hn
  rw [← abs_of_nonneg hn,← abs_mul,abs_of_nonneg hn] at hx
  have hy := abs_sub (M-V*N) ((F-V)*N)
  rw [show M-V*N-(F-V)*N = M-F*N by ring] at hy
  exact hy.trans ((add_le_add h₁ (hx.trans (mul_le_of_le_one_right
    ((abs_nonneg _).trans h₂) hu))).trans_eq (two_mul d).symm)

theorem perturb {F G M N d : ℝ} (hf : 0 < F) (hg : 0 < G) (hn : 0 ≤ N) (hu : N ≤ G)
    (h₁ : |N - M| ≤ d) (h₂ : |G - F| ≤ d) : |N/G - M/F| ≤ 2*d/F := by
  rw [abs_sub_comm]
  apply mass_division (V := G) hf (div_nonneg hn hg.le) ((div_le_one hg).mpr hu)
  · rw [mul_div_cancel₀ _ hg.ne',abs_sub_comm]; exact h₁
  · rw [abs_sub_comm]; exact h₂

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem low {b : ℕ} {B : ℕ → Prop} (ht : ∀ i, B i → i < 2*(b+1)) :
    joint e h b B = mainC (e+2*h) * q (e+2*h)^b * limitLaw e h B := by
  have ha : above e h b B = 0 :=
    (pre e).none fun _ hw hx => (ht _ hx.2).not_ge (above_floor hw hx.1)
  have ho : omitted e h b B = 0 :=
    (pair e h).none fun _ _ hx => (ht _ hx.2).not_ge (omitted_floor hx.1)
  rw [cut_joint he hh,ha,ho,sub_zero,add_zero]

theorem joint_estimate (b : ℕ) (B : ℕ → Prop) :
    |joint e h b B - mainC (e+2*h) * q (e+2*h)^b * limitLaw e h B| ≤
      budget (e+2*h) * q (e+2*h+2)^b := by
  let s := e+2*h
  have hq := pow_pos (qpos s) b
  have ha := above_le e h b B
  have ho : mainC s * q s^b * omitted e h b B ≤ q s^b * missed s b := by
    rw [missed,mul_comm (mainC s),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (omitted_le _ _ _ _) (mainC_pos _).le) hq.le
  have hp := mul_nonneg (mul_pos (mainC_pos s) hq).le (omitted_nn e h b B)
  rw [cut_joint he hh]
  apply le_trans _ (sum_error he hh b)
  apply abs_le.mpr
  dsimp [s] at ho hp
  constructor <;> linarith only [ho,hp,ha,above_nn e h b B]

theorem conditional_estimate (b : ℕ) (B : ℕ → Prop) :
    |givenDeep e h b B - limitLaw e h B| ≤
      2 * budget (e+2*h) / entrance (e+2*h) * t (e+2*h)^b := by
  let s := e+2*h
  have hp := mul_pos (entrance_pos s) (pow_pos (qpos s) b)
  have hd := mul_pos (budget_pos (level (e := e) hh)) (pow_pos (qpos (s+2)) b)
  apply le_trans (mass_division (deep_pos he hh b) (limit_nn _ _ _) (limit_le _ _ _)
    (joint_estimate he hh b B) (deep_estimate he hh b))
  refine (div_le_div_of_nonneg_left (mul_pos zero_lt_two hd).le hp
    (deep_lower he hh b)).trans_eq ?_
  change 2 * (budget s * q (s+2)^b) / (entrance s * q s^b) = 2 * budget s / entrance s * t s^b
  rw [rate]
  have hq := qpos s
  have ha := entrance_pos s
  field_simp

end Levels.Path
