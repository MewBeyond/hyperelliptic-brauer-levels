import Levels.ProductMass

noncomputable section

open Finset

namespace Levels

namespace Mass

variable {α β : Type} (μ : Mass α) (f : α → ℕ)

def score (k : ℕ) (z : ℝ) :=
  ∑' i, pay (k ≤ f i) (z^(f i-k) * μ.w i)

def pgf (z : ℝ) := ∑' i, z^(f i) * μ.w i

theorem score_zero (z : ℝ) : μ.score f 0 z = μ.pgf f z := by simp [pgf,score,pay]

theorem score_sum (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Summable fun i => pay (k ≤ f i) (z^(f i-k) * μ.w i) := by
  refine .of_nonneg_of_le (fun i => pay_nonneg _
    (mul_nonneg (pow_nonneg hz.1 _) (μ.nn i))) (fun i => ?_) μ.total.summable
  exact (pay_le _ (mul_nonneg (pow_nonneg hz.1 _) (μ.nn i))).trans
    (mul_le_of_le_one_left (μ.nn i) (pow_le_one₀ hz.1 hz.2))

theorem pgf_sum {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Summable fun i => z^(f i) * μ.w i := by
  simpa [pay] using μ.score_sum f 0 hz

theorem score_nn (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ μ.score f k z :=
  tsum_nonneg fun i => pay_nonneg _ (mul_nonneg (pow_nonneg hz.1 _) (μ.nn i))

theorem score_le (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    μ.score f k z ≤ 1 := by
  refine le_trans ((μ.score_sum f k hz).tsum_le_tsum (fun i => ?_) μ.total.summable)
    μ.total.tsum_eq.le
  exact (pay_le _ (mul_nonneg (pow_nonneg hz.1 _) (μ.nn i))).trans
    (mul_le_of_le_one_left (μ.nn i) (pow_le_one₀ hz.1 hz.2))

theorem score_step (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    μ.score f k z = μ.prob (fun i => f i = k) + z * μ.score f (k+1) z := by
  unfold score prob
  rw [← tsum_mul_left,← (μ.summable _).tsum_add ((μ.score_sum f (k+1) hz).mul_left z)]
  apply tsum_congr
  intro i
  obtain hl|he|hg := lt_trichotomy (f i) k
  · rw [pay_no hl.not_ge,pay_no hl.ne,pay_no (by omega : ¬k+1 ≤ f i),mul_zero,add_zero]
  · simp [he,pay]
  · rw [pay_yes hg.le,pay_no hg.ne',pay_yes (show k+1 ≤ f i from hg),zero_add,
      show f i-k = f i-(k+1)+1 by omega,pow_succ',mul_assoc]

theorem product_pgf (ν : Mass β) (g : β → ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (μ.prod ν).pgf (fun v => f v.1 + g v.2) z = μ.pgf f z * ν.pgf g z := by
  have ht := (μ.prod ν).pgf_sum (fun v => f v.1 + g v.2) hz
  rw [pgf,ht.tsum_prod]
  have he (i : α) (j : β) : z ^ (f i + g j) * (μ.prod ν).w (i,j) =
      z^f i * μ.w i * (z^g j * ν.w j) := by
    simp only [prod,pow_add]
    ring
  simp only [he,tsum_mul_left,tsum_mul_right,pgf]

end Mass

end Levels
