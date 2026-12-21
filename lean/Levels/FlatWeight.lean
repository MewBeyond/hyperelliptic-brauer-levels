import Levels.Flat

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def flatWeight (e h b : ℕ) :=
  entrance (e+2*h)*q (e+2*h)^b / deep e h b

def renewal (e h b : ℕ) (B : Record → Prop) :=
  (pre e).prob (fun w => h ≤ index w b ∧ B (residual e h b w)) / deep e h b

def ordinary (e : ℕ) (B : Record → Prop) :=
  (pre e).prob (fun v => B (original e v))

def share (e h b : ℕ) (B : Record → Prop) :=
  flatWeight e h b * (post e h).prob (fun v => B (original e v))

def renewalError (e h b : ℕ) :=
  1 - aInf (t e) - flatWeight e h b * (1-A (t e) h)

def renewalTV (e h b : ℕ) := variation (renewal e h b) (ordinary e)

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem flat_upper (b : ℕ) : flatWeight e h b ≤ 1 :=
  (div_le_one (deep_pos he hh b)).mpr (deep_lower he hh b)

theorem flat_lower (b : ℕ) : aInf (t (e+2*h)) ≤ flatWeight e h b := by
  rw [flatWeight,le_div_iff₀ (deep_pos he hh b),entrance_split]
  exact (mul_le_mul_of_nonneg_left (signed he hh b)
    (aInf_pos (tvalid _)).le).trans_eq (by ring)

theorem flat_pos (b : ℕ) : 0 < flatWeight e h b :=
  (aInf_pos (tvalid _)).trans_le (flat_lower he hh b)

theorem flat_defect (b : ℕ) : 1-flatWeight e h b ≤ (Q^h)^2 := by
  have ha := inf_tail e (2*h)
  rw [show Q^(2*h) = (Q^h)^2 by rw [mul_comm 2,pow_mul]] at ha
  exact sub_le_comm.mp (ha.trans (flat_lower he hh b))

theorem flat_empty (b : ℕ) :
    (pre e).w [] ≤ flatWeight e h b * (post e h).w [] := by
  rw [pre_nil,post_nil,← split_A e h,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((inf_mono (by omega : e+h ≤ e+2*h)).trans (flat_lower he hh b)) (Apos (tlt _) _).le

theorem flat_nonempty (b : ℕ) {v : Word} (hv : v ≠ []) :
    flatWeight e h b * (post e h).w v ≤ (pre e).w v :=
  (mul_le_of_le_one_left ((post e h).nn _) (flat_upper he hh b)).trans
    (chance_nonempty e h hv)

theorem renewal_rate (b : ℕ) :
    |renewalError e h b - leadingWide e * Q^h| ≤ 2 * (Q^h)^2 := by
  have hg := abs_le.mp (empty_gap e h)
  have ht : A (t e) h ≤ 1 := (Aanti (tpos e).le (tlt e) (Nat.zero_le _)).trans_eq (Azero _)
  have hp := (Apos (tlt e) h).le
  have hl := sub_nonneg.mpr (flat_upper he hh b)
  have hu := flat_defect he hh b
  rw [renewalError,abs_le]
  constructor
  · linarith [mul_nonneg hl (sub_nonneg.mpr ht)]
  · linarith [mul_nonneg hl hp]

end Levels.Path
