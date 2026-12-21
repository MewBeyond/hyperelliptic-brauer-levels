import Levels.ProductTail

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem chance_nonempty (e h : ℕ) {w : Word} (hw : w ≠ []) :
    (post e h).w w ≤ (pre e).w w := by
  change cond (t e) h w ≤ base (t e) w
  rw [cond,base,← split_A e h]
  apply mul_le_mul_of_nonneg_right _ (Wnn (tpos e).le _)
  apply mul_le_mul_of_nonneg_left _ (Apos (tlt _) _).le
  unfold gate
  split
  next ht =>
    have hw' : 0 < height w := by cases w with
      | nil => contradiction
      | cons i w => exact Nat.succ_pos _
    obtain _|d := h
    · omega
    rw [Dstep,mul_one_div]
    apply le_trans _ (inf_tail e (d+1))
    rw [div_le_iff₀ (Dpos _),mul_comm]
    exact mul_le_mul_of_nonneg_left (Danti (by omega)) (sub_nonneg.mpr (Qpow_le _))
  next =>
    rw [mul_zero]
    exact (aInf_pos (tvalid _)).le

def leadingWide (e : ℕ) : ℝ := aInf (t e)*(4/3*t e)

theorem leadingWide_pos (e : ℕ) : 0 < leadingWide e :=
  mul_pos (aInf_pos (tvalid e)) (mul_pos (by norm_num) (tpos _))

theorem empty_gap (e h : ℕ) :
    |A (t e) h - aInf (t e) - leadingWide e * Q^h| ≤ (Q^h)^2 := by
  have hl := Apos (tlt e) h
  have hu : A (t e) h ≤ 1 := (Aanti (tpos e).le (tlt e) (Nat.zero_le _)).trans_eq (Azero _)
  have hw := aInf_le (tvalid e) h
  have h1 := mul_le_mul_of_nonneg_left (inf_first (e+h)) hl.le
  have h2 := mul_le_mul_of_nonneg_left (inf_second (e+h)) hl.le
  rw [split_A,t_add] at h1 h2
  have hn : 0 ≤ 4/3*t e := by have := tpos e; positivity
  have hb : 4/3*t e ≤ 1 := by
    have ht := (tvalid e).2
    rw [x] at ht
    linarith
  have hj := mul_le_of_le_one_left (Qpow h).le hb
  have h3 := mul_le_of_le_one_left (mul_nonneg hn (Qpow h).le) hu
  have h4 := mul_le_mul_of_nonneg_right hj (Qpow h).le
  have h5 := mul_le_mul_of_nonneg_left hw (mul_nonneg hn (Qpow h).le)
  have h6 := mul_le_of_le_one_left (sq_nonneg (t e * Q^h)) hu
  have h7 := mul_le_of_le_one_left (Qpow h).le (tlt e).le
  have h8 := mul_le_mul h7 h7 (mul_nonneg (tpos e).le (Qpow h).le) (Qpow h).le
  have hd : A (t e) h - aInf (t e) ≤ Q^h := by linarith
  have hc := mul_le_mul_of_nonneg_left hd (mul_nonneg hn (Qpow h).le)
  rw [leadingWide,abs_le]
  constructor <;> linarith

end Levels.Path
