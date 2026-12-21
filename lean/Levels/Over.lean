import Levels.Propagation

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def high (s : ℕ) := 4*q (s+4)
def K (s : ℕ) : ℝ := 1 + 1 / (q (s+2) - high s)
def budget (s : ℕ) := K s + K s / (q s - q (s+2))

theorem gap (s : ℕ) : q (s+2) < q s := by
  rw [qnext]
  exact mul_lt_of_lt_one_right (qpos _) (tlt _)

theorem Kpos {s : ℕ} (hs : 2 ≤ s) : 0 < K s :=
  add_pos one_pos (one_div_pos.mpr (sub_pos.mpr (margin hs)))

theorem budget_pos {s : ℕ} (hs : 2 ≤ s) : 0 < budget s :=
  add_pos (Kpos hs) (div_pos (Kpos hs) (sub_pos.mpr (gap _)))

theorem level {e h : ℕ} (hh : 0 < h) : 2 ≤ e+2*h := by omega
theorem level_step (e h : ℕ) : e+2*(h+1) = e+2*h+2 := by omega

/-- Geometric convolution, with a strict separation of the two bases. -/
theorem convolution {f : ℕ → ℝ} {r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hlt : v < r)
    (h₀ : f 0 ≤ 1) (h : ∀ b, f (b+1) ≤ r * f b + v^b) (b : ℕ) :
    f b ≤ (1 + 1/(r-v)) * r^b := by
  have hgap : 0 < r - v := sub_pos.mpr hlt
  have hl : (r-v)*f b ≤ (r-v+1)*r^b - v^b := by
    induction b with
    | zero =>
      simp only [pow_zero]
      linarith only [mul_le_mul_of_nonneg_left h₀ hgap.le]
    | succ b ih =>
      apply (mul_le_mul_of_nonneg_left (h b) hgap.le).trans
      rw [pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left ih hr.le]
  apply le_of_mul_le_mul_left _ hgap
  rw [← mul_assoc,mul_add,mul_one,mul_one_div_cancel hgap.ne']
  exact hl.trans (sub_le_self _ (pow_nonneg hv _))

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he
include hh
theorem over (b : ℕ) :
    deep e (h+1) b ≤ K (e+2*h) * q (e+2*h+2)^b := by
  have hs := margin (level (e := e) hh)
  apply convolution (f := deep e (h+1)) (qpos _) (mul_nonneg (by norm_num) (qpos _).le)
    hs (deep_le _ _ _)
  intro a
  have hc := hold_step he (Nat.succ_pos h) a
  have ht := crude he (Nat.succ_pos (h+1)) a
  rw [level_step] at hc
  rw [show e + 2 * (h+1+1) = e+2*h+4 by omega] at ht
  exact hc.trans (add_le_add le_rfl ht)

end Levels.Path
