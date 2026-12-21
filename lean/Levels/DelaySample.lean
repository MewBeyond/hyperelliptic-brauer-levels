import Levels.ProfileResults
import Levels.RunTV

noncomputable section

namespace Levels.Batch

open Mat Path Filter Topology

variable {g e : ℕ} (S : Batch g)

def delayMass (h b : ℕ) (P : ℕ → Prop) :=
  frequency fun i => S.event h b i ∧ P (delay h b (S.twist i).observe.widths)
def delayLaw (h b : ℕ) (P : ℕ → Prop) := S.delayMass h b P / S.deepProb h b
def delayTV (e : ℕ) {h : ℕ} (hh : 0 < h) (b : ℕ) :=
  variation (S.delayLaw h b) (waiting e hh).prob

variable {S} {δ : ℝ} (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
include hg ha hs

theorem delay_transfer (h b : ℕ) (P : ℕ → Prop) :
    |S.delayMass h b P - runJoint e h b P| ≤ δ := by
  let T : Report → Prop := fun r => 2*h ≤ r.widths b ∧ P (delay h b r.widths)
  have ht : S.delayMass h b P = S.readout T :=
    frequency_same fun i => and_congr (witness_iff (ha i).marked hg _ _) Iff.rfl
  have hw : target e T = runJoint e h b P := by
    apply Mass.congr
    intro w _
    apply and_congr (width_deep e w b h)
    rw [show (report (encode e w)).widths = _ from funext (width_word e w)]
    exact Iff.rfl
  rw [ht,← hw]
  exact report_error hg ha hs T

variable {h : ℕ} (hh : 0 < h) {b : ℕ} (hp : 0 < S.deepProb h b)
include hh hp

theorem delay_conditional (P : ℕ → Prop) :
    |S.delayLaw h b P - runLaw e h b P| ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) := by
  haveI := hs.finite
  have hu : S.delayMass h b P ≤ S.deepProb h b := frequency_mono fun _ x => x.1
  refine (perturb (deep_pos hs.parity hh b) hp (frequency_nn _) hu
    (delay_transfer hg ha hs h b P) (deep_transfer hg ha hs h b)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg zero_lt_two.le hs.nn)
    (mul_pos (entrance_pos _) (pow_pos (qpos _) _)) (deep_lower hs.parity hh b)

theorem delay_compare :
    |S.delayTV e hh b - runTV e hh b| ≤ 2*δ/(entrance (e+2*h)*q (e+2*h)^b) :=
  compare_tv (delay_conditional hg ha hs hh hp) (run_distance hs.parity hh b)

end Levels.Batch
