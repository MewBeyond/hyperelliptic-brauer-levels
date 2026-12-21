import Levels.Smith

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem t_add (e h : ℕ) : t (e+h) = t e * Q^h := by
  rw [t_formula,t_formula,pow_add,mul_assoc]

theorem split_A (e h : ℕ) :
    A (t e) h * aInf (t (e+h)) = aInf (t e) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Astep,mul_assoc,← t_add,← Nat.add_assoc,← shift_inf,ih]

theorem limit_one (s : ℕ) : aInf (t s) ≤ 1 :=
  (aInf_le (tvalid _) 0).trans_eq (Azero _)

theorem inf_mono : Monotone (fun j => aInf (t j)) := by
  refine monotone_nat_of_le_succ fun j => ?_
  dsimp only
  rw [shift_inf j]
  nlinarith [aInf_pos (tvalid (j+1)),tpos j]

theorem A_first {u : ℝ} (hu : Admissible u) (h : ℕ) :
    1-(4/3)*u*(1-Q^h) ≤ A u h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Astep,pow_succ]
    have hh := mul_le_of_le_one_left (mul_nonneg hu.1 (Qpow h).le)
      ((Aanti hu.1 hu.lt (Nat.zero_le h)).trans_eq (Azero _))
    rw [Q] at *
    linarith

theorem inf_first (e : ℕ) : 1-4/3*t e ≤ aInf (t e) := by
  apply ge_of_tendsto' (Alimit (tvalid e))
  intro i
  exact le_trans (by nlinarith [tpos e,Qpow i]) (A_first (tvalid e) i)

theorem inf_tail (e h : ℕ) :
    1-Q^h ≤ aInf (t (e+h)) := by
  refine le_trans ?_ (inf_first (e+h))
  rw [t_add]
  have ht := (tvalid e).2
  rw [x] at ht
  nlinarith [Qpow h]

theorem inf_second (e : ℕ) :
    aInf (t e) ≤ 1-4/3*t e + (t e)^2 := by
  suffices hb : ∀ h : ℕ, A (t e) h ≤ 1-4/3*t e*(1-Q^h)+(t e)^2 by
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one Qpos.le Qlt
    have hl := ((hz.const_sub 1).const_mul (4/3*t e)).const_sub 1
    have h := le_of_tendsto_of_tendsto' (Alimit (tvalid e))
      (hl.add_const ((t e)^2)) hb
    simpa using h
  intro h
  suffices hk : A (t e) h ≤ 1-4/3*t e*(1-Q^h)+(t e)^2*(1-Q^h)^2 by
    have hi : (1-Q^h)^2 ≤ 1 := by nlinarith [Qpow h,Qpow_le h]
    exact hk.trans (by nlinarith [sq_nonneg (t e)])
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Astep,pow_succ]
    have hh := mul_le_mul_of_nonneg_right (A_first (tvalid e) h)
      (mul_nonneg (tpos e).le (Qpow h).le)
    have hl := mul_nonneg (sq_nonneg (t e)) (mul_nonneg (Qpow h).le (sub_nonneg.mpr (Qpow_le h)))
    have hu := sq_nonneg (t e*Q^h)
    unfold Q at *
    linarith

end Levels.Path
