import Levels.Restart
import Levels.Tilt

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem forward_nn (e d h : ℕ) : 0 ≤ forward e d h := (post _ _).nn_prob _
theorem forward_le (e d h : ℕ) : forward e d h ≤ 1 := (post _ _).le_one _

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem propagation (b : ℕ) :
    HasSum (fun i => atom e (h+i) b * forward e (h+i) h) (deep e h (b+1)) := by
  have ht := (pre e).tail (fun w => index w b) h (fun w => h ≤ index w (b+1))
  have ha : (pre e).prob (fun w => h ≤ index w (b+1) ∧ h ≤ index w b) =
      deep e h (b+1) :=
    (pre e).congr fun _ hw =>
      ⟨And.left,fun hx => ⟨hx,hx.trans (pre_sorted hw (Nat.le_succ _))⟩⟩
  rw [ha] at ht
  convert ht using 1
  funext i
  rw [forward,← restart he (show 0 < h+i by omega)]
  exact (pre e).congr fun _ _ => and_comm

theorem deep_step (b : ℕ) : deep e h (b+1) ≤ deep e h b * (4 * q (e+2*h)) := by
  have ha := propagation he hh b
  have hb := (deep_series e h b).mul_right (4 * q (e+2*h))
  rw [← ha.tsum_eq,← hb.tsum_eq]
  exact ha.summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
    (forward_bound he _ h) (atom_nn _ _ _)) hb.summable

theorem crude (b : ℕ) : deep e h b ≤ (4 * q (e+2*h))^b := by
  induction b with
  | zero => rw [pow_zero]; exact deep_le _ _ _
  | succ b ih =>
    rw [pow_succ]
    exact (deep_step he hh b).trans (mul_le_mul_of_nonneg_right ih
      (mul_nonneg (by norm_num) (qpos _).le))

theorem hold_step (b : ℕ) :
    deep e h (b+1) ≤ q (e+2*h) * deep e h b + deep e (h+1) b := by
  have ht := restart he hh b (fun v => h ≤ height v)
  rw [show (post e h).prob (fun v => h ≤ height v) = _ from forward_self he h] at ht
  rw [deep,(pre e).split _ (fun w => index w b = h)]
  apply add_le_add
  · rw [mul_comm]
    refine le_trans (b := atom e h b * q (e+2*h)) ?_
      (mul_le_mul_of_nonneg_right (show atom e h b ≤ deep e h b by
        rw [deep_split]; exact le_add_of_nonneg_right (deep_nn _ _ _)) (qpos _).le)
    rw [← ht]
    exact (pre e).mono fun _ _ hp => hp.symm
  · apply (pre e).mono
    intro w hw hp
    have ha : index w (b+1) ≤ index w b := pre_sorted hw (Nat.le_succ b)
    omega

end Levels.Path
