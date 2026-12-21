import Levels.SharpTV
import Levels.GeometricLaw
import Levels.DigitsInd
import Levels.TiltLaw

noncomputable section

open Finset

namespace Levels

open scoped Classical

open Mat Path

def frequency {I : Type} (P : I → Prop) := (number P : ℝ) / Nat.card I

theorem frequency_same {I : Type} {P Q : I → Prop} (h : ∀ x, P x ↔ Q x) :
    frequency P = frequency Q := by rw [frequency,frequency,number_congr h]

theorem frequency_nn {I : Type} (P : I → Prop) : 0 ≤ frequency P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem frequency_mono {I : Type} [Finite I] {P Q : I → Prop}
    (h : ∀ x, P x → Q x) : frequency P ≤ frequency Q := by
  have hn : number Q = number P + number (fun i => Q i ∧ ¬ P i) := by
    rw [number_part Q P]
    congr 1
    exact number_congr fun i => ⟨And.right,fun p => ⟨h i p,p⟩⟩
  rw [frequency,frequency,hn]
  exact div_le_div_of_nonneg_right (by simp) (Nat.cast_nonneg _)

theorem frequency_pos {I : Type} [Finite I] [Nonempty I] {P : I → Prop} :
    0 < frequency P ↔ ∃ i, P i := by
  rw [frequency,div_pos_iff_of_pos_right (Nat.cast_pos.mpr Nat.card_pos),
    Nat.cast_pos,number_pos]

/-- One record per character, with no size weighting by the marked group. -/
structure Batch (g : ℕ) where
  I : Type
  twist : I → Twist g

namespace Batch

variable {g : ℕ} (S : Batch g)

/-- The sequence estimate is the only statistical input. The random model
is written here with the original matrix path weights. -/
structure SequenceBound (e : ℕ) (δ : ℝ) : Prop where
  finite : Finite S.I
  populated : Nonempty S.I
  parity : e ≤ 1
  fixed : ∀ i, (S.twist i).K.ranks 0 % 2 = e
  smith : ∀ P : Trace → Prop,
    |frequency (fun i => P ((S.twist i).K.ranks)) -
      (model e parity).prob (fun w => P (encode e w))| ≤ δ

def Arithmetic := ∀ i, (S.twist i).Good
def readout (P : Report → Prop) := frequency (fun i => P (S.twist i).observe)
def event (h b : ℕ) (i : S.I) := witnesses (S.twist i).D (2*h) b
def deepProb (h b : ℕ) := frequency (S.event h b)
def orderExcess (h b : ℕ) (i : S.I) :=
  Nat.log 2 (Nat.card (S.twist i).G) - 2*h*(b+1)
def jointProb (h b : ℕ) (B : ℕ → Prop) :=
  frequency (fun i => S.event h b i ∧ B (S.orderExcess h b i))
def condLaw (h b : ℕ) (B : ℕ → Prop) := S.jointProb h b B / S.deepProb h b
def condTV (e h b : ℕ) := variation (S.condLaw h b) (limitLaw e h)
def anyPeriod (a b : ℕ) := frequency (fun i => 0 < survivors (S.twist i).D a b)

theorem deep_nn (h b : ℕ) : 0 ≤ S.deepProb h b := frequency_nn _
theorem joint_nn (h b : ℕ) (B : ℕ → Prop) : 0 ≤ S.jointProb h b B := frequency_nn _
theorem joint_le [Finite S.I] (h b : ℕ) (B : ℕ → Prop) : S.jointProb h b B ≤ S.deepProb h b :=
  frequency_mono fun _ hj => hj.1

theorem exists_twist [Finite S.I] [Nonempty S.I] (h b : ℕ) :
    0 < S.deepProb h b ↔ ∃ i, witnesses (S.twist i).D (2*h) b := frequency_pos

end Batch

def target (e : ℕ) (P : Report → Prop) :=
  (pre e).prob (fun w => P (report (encode e w)))

end Levels
