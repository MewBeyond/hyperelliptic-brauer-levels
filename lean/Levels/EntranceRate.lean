import Levels.EmptyMass

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem g_above (s m : ℕ) :
    gprod (s+m) ≤ gprod s * (1 - x^s + x^(s+m) + x^s*(x^s-x^(s+m))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : gprod s * (1-x^s) ≤ gprod (s+m) := by
      refine le_trans ?_ (g_compare _ _)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (xpow _).le) (gpos _).le
    have hl := mul_le_mul_of_nonneg_right hb (xpow (s+m+1)).le
    rw [← Nat.add_assoc,gstep,mul_one_sub]
    rw [pow_succ] at hl ⊢
    unfold x at *
    linarith only [ih,hl]

theorem g_squeeze (s : ℕ) :
    1 - x^s ≤ gInf / gprod s ∧ gInf / gprod s ≤ 1 - x^s + (x^s)^2 := by
  have hi : Tendsto (fun m : ℕ => s+m) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono fun _ h => by omega
  have hg := glimit.comp hi
  have hx := (tendsto_pow_atTop_nhds_zero_of_lt_one xpos.le xlt).comp hi
  have hl := (hx.const_add (1-x^s)).const_mul (gprod s)
  have hu := ((hx.const_add (1-x^s)).add
    ((hx.const_sub (x^s)).const_mul (x^s))).const_mul (gprod s)
  have h1 := le_of_tendsto_of_tendsto' hl hg (g_compare s)
  have h2 := le_of_tendsto_of_tendsto' hg hu (g_above s)
  rw [le_div_iff₀ (gpos _),div_le_iff₀ (gpos _)]
  constructor <;> linarith

theorem dInf_le : dInf ≤ 1 := le_of_tendsto' Dlimit Dle

theorem aInf_lower (u : ℝ) (hu : Admissible u) : 1/4 ≤ aInf u :=
  gInf_lower.trans (le_of_tendsto_of_tendsto' glimit (Alimit hu) (le_A hu))

theorem entrance_below (s : ℕ) : q s / 4 ≤ entrance s := by
  rw [entrance,le_div_iff₀ (gpos _)]
  exact (mul_le_of_le_one_right (by have := qpos s; positivity) (gle s)).trans
    (by linarith [mul_le_mul_of_nonneg_left (aInf_lower x xvalid) (qpos s).le])

theorem entrance_ratio (s : ℕ) : dInf * entrance s / q s = gInf / gprod s := by
  rw [entrance,split_inf]
  have hq := qpos s
  have hg := gpos s
  field_simp

theorem A_remainder {s : ℕ} (hs : 2 ≤ s) :
    1 ≤ aInf (t s) * (1+(x^s)^2) := by
  have hu : x^s ≤ x^2 := pow_le_pow_of_le_one xpos.le xlt.le hs
  rw [x2,Q] at hu
  have hw : (x^s)^2 ≤ 1/2 := by nlinarith [xpow s]
  have ht : t s = (x^s)^2/2 := by
    rw [t,pow_succ,mul_comm 2,pow_mul,x]
    ring
  have ha := inf_first s
  rw [ht] at ha ⊢
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (x^s)),
    mul_le_mul_of_nonneg_right ha (sq_nonneg (x^s))]

end Levels.Path
