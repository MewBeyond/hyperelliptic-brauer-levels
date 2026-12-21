import Levels.Samples

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

variable {g e : ℕ} {S : Batch g} {δ : ℝ}

theorem SequenceBound.nn (hs : S.SequenceBound e δ) : 0 ≤ δ :=
  (abs_nonneg _).trans (hs.smith (fun _ => True))

variable (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
include hg ha

theorem period {a : ℕ} (h : 0 < a) (b : ℕ) :
    S.anyPeriod a b = S.deepProb 1 (b+a-1) := by
  apply frequency_same
  intro i
  exact period_shift (ha i).marked hg (ha i).duality h b

theorem deep_eq (h b : ℕ) :
    S.deepProb h b = S.readout (fun r => 2*h ≤ r.widths b) := by
  apply frequency_same
  intro i
  exact witness_iff (ha i).marked hg _ _

theorem joint_eq (h b : ℕ) (P : ℕ → Prop) :
    S.jointProb h b P =
      S.readout (fun r => 2*h ≤ r.widths b ∧ P (r.logOrder-2*h*(b+1))) := by
  apply frequency_same
  intro i
  exact and_congr (witness_iff (ha i).marked hg _ _) Iff.rfl

theorem event_floor {h b : ℕ} {i : S.I} (hi : S.event h b i) :
    2*h*(b+1) ≤ Nat.log 2 (Nat.card (S.twist i).G) :=
  witness_floor (ha i).marked hg hi

include hs

theorem report_error (P : Report → Prop) : |S.readout P - target e P| ≤ δ := by
  have ht := hs.smith (fun r => P (report r))
  rw [model_eq] at ht
  have hu : S.readout P = frequency (fun i => P (report (S.twist i).K.ranks)) :=
    frequency_same fun i => by rw [(ha i).observe_eq hg]
  rw [hu]
  exact ht

theorem joint_law : variation S.readout (target e) ≤ δ :=
  variation_le (report_error hg ha hs)

theorem deep_transfer (h b : ℕ) : |S.deepProb h b - deep e h b| ≤ δ := by
  rw [deep_eq hg ha h b]
  have heq : target e (fun r => 2*h ≤ r.widths b) = deep e h b :=
    (pre e).congr fun w _ => width_deep e w b h
  rw [← heq]
  exact report_error hg ha hs _

theorem excess_transfer (h b : ℕ) (B : ℕ → Prop) :
    |S.jointProb h b B - joint e h b B| ≤ δ := by
  rw [joint_eq hg ha h b B]
  have heq : target e (fun r => 2*h ≤ r.widths b ∧ B (r.logOrder-2*h*(b+1))) =
      joint e h b B := by
    apply (pre e).congr
    intro w _
    simp only [width_deep,order_word,excess]
  rw [← heq]
  exact report_error hg ha hs _

end Levels.Batch
