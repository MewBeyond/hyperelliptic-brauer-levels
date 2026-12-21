import Levels.GainEstimate
import Levels.Backward

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def secondaryError (s : ℕ) := budget (s+2) / (q s - q (s+4))

theorem secondary_pos (s : ℕ) : 0 < secondaryError s :=
  div_pos (budget_pos (by omega)) (sub_pos.mpr ((gap (s+2)).trans (gap s)))

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem two_terms (b : ℕ) :
    |discrepancy e h b - second (e+2*h) * q (e+2*h+2)^b| ≤
      secondaryError (e+2*h) * q (e+2*h+4)^b := by
  let s := e+2*h
  let J := fun i => discrepancy e h i - second s * q (s+2)^i
  apply backward (qpos (s+4)).le ((gap (s+2)).trans (gap s)) (J := J)
  · have ht := (tendsto_const_nhds (x := mainC s)).sub (normalized_limit he hh)
    have hh' := ht.sub (vanishing_ratio (qpos (s+2)).le (gap s) (second s))
    have hlim : mainC s - mainC (e+2*h) - 0 = 0 := by simp [s]
    rw [hlim] at hh'
    apply hh'.congr'
    apply Eventually.of_forall
    intro i
    change mainC s - deep e h i / q s^i - second s * q (s+2)^i / q s^i =
      (mainC s * q s^i - deep e h i - second s * q (s+2)^i) / q s^i
    rw [sub_div,sub_div,mul_div_cancel_right₀ _ (pow_pos (qpos _) _).ne']
  · intro i
    have hd : q s * J i - J (i+1) =
        (deep e h (i+1) - q s * deep e h i) - gain s * mainC (s+2) * q (s+2)^i := by
      rw [← second_mul s]
      dsimp only [J,discrepancy,s]
      rw [pow_succ,pow_succ]
      ring
    rw [hd]
    exact gain_estimate he hh i

theorem sharp_probability :
    Tendsto (fun b => discrepancy e h b / q (e+2*h+2)^b) atTop
      (𝓝 (second (e+2*h))) :=
  scaled_limit (qpos _).le (gap _) (two_terms he hh)

theorem leading_scaled :
    Tendsto (fun b => discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) / t (e+2*h)^b)
      atTop (𝓝 (second (e+2*h)/mainC (e+2*h))) := by
  apply ((sharp_probability he hh).div_const (mainC _)).congr'
  apply Eventually.of_forall
  intro b
  dsimp only
  rw [rate]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Levels.Path
