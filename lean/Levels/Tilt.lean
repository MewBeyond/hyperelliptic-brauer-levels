import Levels.Cut

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem cdf_nil (s b : ℕ) : aInf (t s) ≤ prefixCDF s b := by
  rw [← pre_nil,← Mass.point,prefixCDF]
  exact (pre s).mono (fun p _ hp => by subst p; simp)

theorem hit_before {e h : ℕ} (hh : 0 < h) (b : ℕ) :
    hit e h (b+1) ≤ deep e (h+1) b := by
  apply (pre e).mono
  intro w _ hw
  have ht := hw.2 b (Nat.lt_succ_self b)
  omega

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem atom_lower (b : ℕ) :
    entrance (e+2*h) * q (e+2*h)^b ≤ atom e h b := by
  rw [atom_eq he hh,entrance_split,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (cdf_nil _ _) (mul_pos (mainC_pos _) (pow_pos (qpos _) _)).le

theorem deep_lower (b : ℕ) :
    entrance (e+2*h) * q (e+2*h)^b ≤ deep e h b := by
  rw [deep_split]
  exact (atom_lower he hh b).trans (le_add_of_nonneg_right (deep_nn _ _ _))

theorem deep_pos (b : ℕ) : 0 < deep e h b :=
  (mul_pos (entrance_pos _) (pow_pos (qpos _) _)).trans_le (deep_lower he hh b)

theorem tilt (i : ℕ) : hit e h i / q (e+2*h)^i =
    mainC (e+2*h) * (pre (e+2*h)).prob (fun p => p.length = i) := by
  rw [hit_eq he hh,mul_right_comm,mul_div_cancel_right₀ _ (pow_pos (qpos _) _).ne']

theorem tilt_sum :
    HasSum (fun i => hit e h i / q (e+2*h)^i) (mainC (e+2*h)) := by
  have hs := (pre (e+2*h)).sum_of_fibers List.length (fun _ => True)
  simpa only [tilt he hh,true_and,Mass.all,mul_one] using hs.mul_left (mainC (e+2*h))

theorem omit_sum (b : ℕ) :
    HasSum (fun j => hit e h (b+1+j) / q (e+2*h)^(b+1+j)) (missed (e+2*h) b) := by
  have hs := (pre (e+2*h)).tail_all List.length (b+1)
  simp only [tilt he hh,missed]
  exact hs.mul_left _

theorem first_hit (b : ℕ) : deep e h b =
    deep e (h+1) b + q (e+2*h)^b * (mainC (e+2*h) - missed (e+2*h) b) := by
  rw [deep_split, atom_eq he hh,← eq_sub_of_add_eq (hit_split (e+2*h) b)]
  ring

end Levels.Path
