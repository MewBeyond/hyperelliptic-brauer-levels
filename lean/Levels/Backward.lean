import Levels.TiltBound

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem vanishing_ratio {q r : ℝ} (hr : 0 ≤ r) (hl : r < q) (a : ℝ) :
    Tendsto (fun b : ℕ => a*r^b/q^b) atTop (𝓝 0) := by
  have hq := hr.trans_lt hl
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hq.le) ((div_lt_one hq).mpr hl)).const_mul a
  simpa only [mul_zero,div_pow,← mul_div_assoc] using ht

/-- Solve a backwards recurrence with its terminal value specified at infinity. -/
theorem backward {q u A : ℝ} (hu : 0 ≤ u) (hl : u < q) {J : ℕ → ℝ}
    (ht : Tendsto (fun i => J i / q^i) atTop (𝓝 0))
    (hd : ∀ i, |q * J i - J (i+1)| ≤ A * u^i) (b : ℕ) :
    |J b| ≤ A / (q-u) * u^b := by
  let B := A/(q-u)
  let f := fun i : ℕ => (|J i| - B*u^i) / q^i
  have hq := hu.trans_lt hl
  have hB : B * (q-u) = A := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    have hy := (abs_sub_abs_le_abs_sub (q * J i) (J (i+1))).trans (hd i)
    rw [abs_mul,abs_of_pos hq] at hy
    unfold f
    rw [div_le_div_iff₀ (pow_pos hq _) (pow_pos hq _),pow_succ q,pow_succ u,
      mul_comm (q^i),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_pos hq _).le
    linarith only [hy,congrArg (fun z => z * u^i) hB]
  have hf : Tendsto f atTop (𝓝 0) := by
    have ha := ht.abs.sub (vanishing_ratio hu hl B)
    simpa only [f,sub_div,abs_div,abs_of_pos (pow_pos hq _),abs_zero,sub_zero] using ha
  have hb := hm.ge_of_tendsto hf b
  unfold f at hb
  rw [div_le_iff₀ (pow_pos hq _),zero_mul,sub_nonpos] at hb
  exact hb

theorem scaled_limit {A B r u : ℝ} {d : ℕ → ℝ} (hu : 0 ≤ u) (hl : u < r)
    (he : ∀ i, |d i - A * r^i| ≤ B * u^i) :
    Tendsto (fun i => d i/r^i) atTop (𝓝 A) := by
  have hr := hu.trans_lt hl
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (vanishing_ratio hu hl B))
  rw [Real.dist_eq,div_sub' (pow_pos hr _).ne',mul_comm (r^i) A,
    abs_div,abs_of_pos (pow_pos hr _)]
  exact div_le_div_of_nonneg_right (he i) (pow_pos hr _).le

end Levels.Path
