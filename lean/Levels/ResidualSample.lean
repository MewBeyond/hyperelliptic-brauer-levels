import Levels.RenewalImage
import Levels.ResidualGroup

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

variable {g e : ℕ} (S : Batch g) {α : Type}

def residualMass (h b : ℕ) (B : Record → Prop) := frequency fun i =>
  S.event h b i ∧ B (rest h b (S.twist i).observe)
def residualLaw (h b : ℕ) (B : Record → Prop) := S.residualMass h b B / S.deepProb h b
def usualLaw (B : Record → Prop) := S.readout (B ∘ initial)
def residualTV (h b : ℕ) (f : Record → α) :=
  variation (project f (S.residualLaw h b)) (project f S.usualLaw)

variable {S} {δ : ℝ} (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
include hg ha hs

theorem residual_transfer (h b : ℕ) (B : Record → Prop) :
    |S.residualMass h b B - (pre e).prob
      (fun w => h ≤ index w b ∧ B (residual e h b w))| ≤ δ := by
  let T : Report → Prop := fun r => 2*h ≤ r.widths b ∧ B (rest h b r)
  have h1 : S.residualMass h b B = S.readout T :=
    frequency_same fun i => and_congr (witness_iff (ha i).marked hg _ _) Iff.rfl
  have h2 : target e T =
      (pre e).prob (fun w => h ≤ index w b ∧ B (residual e h b w)) :=
    (pre e).congr fun w _ => and_congr (width_deep e w b h) Iff.rfl
  rw [h1,← h2]
  exact report_error hg ha hs T

theorem ordinary_transfer (f : Record → α) (P : α → Prop) :
    |project f S.usualLaw P - project f (ordinary e) P| ≤ δ :=
  report_error hg ha hs ((P ∘ f) ∘ initial)

theorem renewal_transfer {h b : ℕ} (hh : 0 < h) (hp : 0 < S.deepProb h b)
    (f : Record → α) (P : α → Prop) :
    |project f (S.residualLaw h b) P - project f (renewal e h b) P| ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) := by
  haveI := hs.finite
  have hu : S.residualMass h b (P ∘ f) ≤ S.deepProb h b :=
    frequency_mono fun _ x => x.1
  refine (perturb (deep_pos hs.parity hh b) hp (frequency_nn _) hu
    (residual_transfer hg ha hs h b _) (deep_transfer hg ha hs h b)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg zero_lt_two.le hs.nn)
    (mul_pos (entrance_pos _) (pow_pos (qpos _) _)) (deep_lower hs.parity hh b)

end Levels.Batch
