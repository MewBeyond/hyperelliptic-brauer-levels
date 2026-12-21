import Levels.Delay
import Levels.OneDeficit
import Levels.HoldExit

noncomputable section

namespace Levels.Path

open Mat Filter Topology

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)

def waiting (e : ℕ) {h : ℕ} (hh : 0 < h) : Mass ℕ where
  w k := (1-q (e+2*h)) * q (e+2*h)^k
  nn k := mul_nonneg (sub_nonneg.mpr (qle _)) (pow_pos (qpos _) _).le
  total := by
    have hs := qlt (level (e := e) hh)
    have ht := (hasSum_geometric_of_lt_one (qpos _).le hs).mul_left (1-q (e+2*h))
    rwa [mul_inv_cancel₀ (sub_pos.mpr hs).ne'] at ht

def runMass (he : e ≤ 1) (hh : 0 < h) (b : ℕ) : Mass ℕ where
  w k := runLaw e h b (fun i => i = k)
  nn k := div_nonneg ((pre e).nn_prob _) (deep_nn _ _ _)
  total := by
    have ht := ((pre e).sum_of_fibers (runLength h b)
      (fun w => h ≤ index w b)).mul_right (deep e h b)⁻¹
    rw [show (pre e).prob (fun w => h ≤ index w b) = _ from
      (rfl : _ = deep e h b),mul_inv_cancel₀ (deep_pos he hh b).ne'] at ht
    simpa only [runLaw,runJoint,div_eq_mul_inv] using ht

theorem run_prob (b : ℕ) (P : ℕ → Prop) :
    (runMass he hh b).prob P = runLaw e h b P := by
  let L := runLength h b
  have ht := (pre e).sum_of_fibers L (fun w => h ≤ index w b ∧ P (L w))
  unfold runLaw runJoint
  rw [← ht.tsum_eq,← tsum_div_const,Mass.prob]
  apply tsum_congr
  intro j
  by_cases hj : P j
  · rw [pay_yes hj]
    exact congrArg (fun n => n / deep e h b)
      ((pre e).congr fun w _ => ⟨fun hw => ⟨⟨hw.1,(congrArg P hw.2).mpr hj⟩,hw.2⟩,
        fun hw => ⟨hw.1.1,hw.2⟩⟩)
  · rw [pay_no hj]
    rw [(pre e).none (E := fun w => (h ≤ index w b ∧ P (L w)) ∧ L w = j)
      (fun _ _ hw => hj (hw.2 ▸ hw.1.2)),zero_div]

theorem run_gain (b : ℕ) :
    (waiting e hh).w 0 - (runMass he hh b).w 0 =
      (deep e h (b+1) - q (e+2*h) * deep e h b) / deep e h b := by
  simp only [waiting,runMass,runLaw,run_atom hh,Nat.add_zero,pow_zero,mul_one]
  rw [sub_div' (deep_pos he hh b).ne']
  congr 1
  ring

theorem run_ge (b k : ℕ) (hk : k ≠ 0) :
    (waiting e hh).w k ≤ (runMass he hh b).w k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [waiting,runMass,runLaw,run_atom hh,le_div_iff₀ (deep_pos he hh b)]
  exact later_exit he hh b j

theorem run_le (b : ℕ) : (runMass he hh b).w 0 ≤ (waiting e hh).w 0 := by
  rw [← sub_nonneg,run_gain]
  exact div_nonneg ((mul_pos (entrance_pos _) (pow_pos (qpos _) _)).le.trans
    (gain_floor he hh b)) (deep_nn _ _ _)

end Levels.Path
