import Levels.Strong
import Levels.TiltBound

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def mixed (e h b d : ℕ) :=
  (pre e).prob (fun w => d ≤ index w b ∧ h ≤ index w (b+1))

theorem mixed_le (e h b d : ℕ) : mixed e h b d ≤ deep e d b :=
  (pre e).mono fun _ _ hp => hp.1

theorem mixed_start (e h b : ℕ) : mixed e h b h = deep e h (b+1) :=
  (pre e).congr fun _ hw => ⟨And.right,fun p =>
    ⟨p.trans (pre_sorted hw (Nat.le_succ b)),p⟩⟩

variable {e h : ℕ} (he : e ≤ 1)
include he

theorem mixed_atom (h b : ℕ) {d : ℕ} (hd : 0 < d) :
    (pre e).prob (fun w => index w b = d ∧ h ≤ index w (b+1)) =
      atom e d b * forward e d h :=
  restart he hd b (fun v => h ≤ height v)

theorem mixed_step (h b : ℕ) {d : ℕ} (hd : 0 < d) :
    mixed e h b d = atom e d b * forward e d h + mixed e h b (d+1) := by
  rw [mixed,(pre e).split _ (fun w => index w b = d),← mixed_atom he h b hd]
  congr 1
  · apply Mass.congr
    intro _ _
    exact ⟨fun hp => ⟨hp.2,hp.1.2⟩,fun hp => ⟨⟨hp.1.ge,hp.2⟩,hp.1⟩⟩
  · apply Mass.congr
    intro _ _
    exact ⟨fun hp => ⟨by omega,hp.1.2⟩,fun hp => ⟨⟨by omega,hp.2⟩,by omega⟩⟩

variable (hh : 0 < h)
include hh

theorem mixed_ge (b : ℕ) {d : ℕ} (hd : h ≤ d) :
    deep e d b * q (e+2*h) ≤ mixed e h b d := by
  have hs := ((deep_series e d b).mul_right (q (e+2*h)))
  have ht := (pre e).tail (fun w => index w b) d (fun w => h ≤ index w (b+1))
  have heq : mixed e h b d =
      (pre e).prob (fun w => h ≤ index w (b+1) ∧ d ≤ index w b) :=
    (pre e).congr fun _ _ => and_comm
  rw [heq,← hs.tsum_eq,← ht.tsum_eq]
  apply hs.summable.tsum_le_tsum _ ht.summable
  intro i
  apply le_trans (mul_le_mul_of_nonneg_left
    (forward_ge he hh (show h ≤ d+i by omega)) (atom_nn _ _ _))
  rw [← mixed_atom he h b (show 0 < d+i by omega)]
  exact (pre e).mono fun _ _ hp => hp.symm

theorem increment (b : ℕ) :
    deep e h (b+1) - q (e+2*h) * deep e h b =
      gain (e+2*h) * atom e (h+1) b +
      (mixed e h b (h+2) - deep e (h+2) b * q (e+2*h)) := by
  rw [← mixed_start,mixed_step he h b hh,mixed_step he h b (Nat.succ_pos h),
    forward_self he,forward_next he,deep_split e h,deep_split e (h+1)]
  ring

theorem gain_floor (b : ℕ) :
    entrance (e+2*h+2) * q (e+2*h+2)^(b+1) ≤
      deep e h (b+1) - q (e+2*h)*deep e h b := by
  rw [increment he hh]
  refine le_add_of_le_of_nonneg ?_ (sub_nonneg.mpr (mixed_ge he hh b (by omega)))
  have ha := atom_lower he (Nat.succ_pos h) b
  rw [level_step] at ha
  rw [pow_succ,← mul_assoc,mul_comm _ (q _)]
  exact mul_le_mul (gain_lower (level hh)) ha
    (mul_pos (entrance_pos _) (pow_pos (qpos _) _)).le (gain_pos (level hh)).le

end Levels.Path
