import Levels.ProfileRate
import Levels.Rejoin
import Levels.MetricTransfer

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

variable {g e : ℕ} (S : Batch g)

def profileMass (h b : ℕ) (P : Profile → Prop) :=
  frequency fun i => S.event h b i ∧ P (trim h b (S.twist i).observe)
def profileLaw (h b : ℕ) (P : Profile → Prop) := S.profileMass h b P / S.deepProb h b
def profileTV (e h b : ℕ) := variation (S.profileLaw h b) (independent e h)
def conditionalReport (h b : ℕ) (P : Report → Prop) :=
  frequency (fun i => S.event h b i ∧ P (S.twist i).observe) / S.deepProb h b

variable {S} {δ : ℝ} (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
include hg ha

theorem recover (h b : ℕ) (P : Report → Prop) :
    S.conditionalReport h b P = S.profileLaw h b (P ∘ rebuild h b) := by
  unfold conditionalReport profileLaw profileMass
  congr 1
  apply frequency_same
  intro i
  exact and_congr_right fun hE => by
    rw [Function.comp_apply,restore_output hg (ha i) hE]

include hs

theorem profile_transfer (h b : ℕ) (P : Profile → Prop) :
    |S.profileMass h b P - bothMass e h b P| ≤ δ := by
  let T : Report → Prop := fun r => 2*h ≤ r.widths b ∧ P (trim h b r)
  have ht : S.profileMass h b P = S.readout T :=
    frequency_same fun i => and_congr (witness_iff (ha i).marked hg _ _) Iff.rfl
  have hw : target e T = bothMass e h b P :=
    (pre e).congr fun w _ => and_congr (width_deep e w b h) Iff.rfl
  rw [ht,← hw]
  exact report_error hg ha hs T

variable {h : ℕ} (hh : 0 < h) {b : ℕ} (hp : 0 < S.deepProb h b)
include hh hp

theorem profile_conditional (P : Profile → Prop) :
    |S.profileLaw h b P - conditioned e h b P| ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) := by
  haveI := hs.finite
  have hu : S.profileMass h b P ≤ S.deepProb h b := frequency_mono fun _ x => x.1
  refine (perturb (deep_pos hs.parity hh b) hp (frequency_nn _) hu
    (profile_transfer hg ha hs h b P) (deep_transfer hg ha hs h b)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg zero_lt_two.le hs.nn)
    (mul_pos (entrance_pos _) (pow_pos (qpos _) _)) (deep_lower hs.parity hh b)

theorem profile_compare :
    |S.profileTV e h b - fullTV e h b| ≤ 2*δ/(entrance (e+2*h)*q (e+2*h)^b) :=
  compare_tv (profile_conditional hg ha hs hh hp) (profile_distance hs.parity hh b)

theorem profile_upper_bound :
    S.profileTV e h b ≤ 2*δ/(entrance (e+2*h)*q (e+2*h)^b) +
      budget (e+2*h)/mainC (e+2*h)*t (e+2*h)^b := by
  have hu := (abs_le.mp (profile_compare hg ha hs hh hp)).2
  exact (sub_le_iff_le_add.mp hu).trans
    (add_le_add le_rfl (profile_upper hs.parity hh b))

theorem output_upper_bound :
    variation (S.conditionalReport h b) (fun P => independent e h (P ∘ rebuild h b)) ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) + budget (e+2*h)/mainC (e+2*h)*t (e+2*h)^b := by
  refine le_trans (b := S.profileTV e h b) ?_ (profile_upper_bound hg ha hs hh hp)
  have ht (T : Profile → Prop) :=
    (abs_sub_le (S.profileLaw h b T) (conditioned e h b T) (independent e h T)).trans
      (add_le_add (profile_conditional hg ha hs hh hp T)
        (profile_distance hs.parity hh b T))
  apply variation_le
  intro P
  rw [recover hg ha]
  exact le_variation ht _

end Levels.Batch
