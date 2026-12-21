import Levels.Renewal

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {α : Type} {e h : ℕ}

/-- Any statistic which still distinguishes the trivial group in the reference law. -/
def ReadsZero (e : ℕ) (f : Record → α) : Prop :=
  ∃ B : α → Prop, ∀ v : Word, B (f (original e v)) ↔ v = []

theorem bits_zero (e : ℕ) : ReadsZero e Record.bits := by
  refine ⟨fun n => n = 0,fun v => ?_⟩
  change (report (encode e v)).logOrder = 0 ↔ _
  rw [order_word]; simp [size_zero]

theorem shape_zero (e : ℕ) : ReadsZero e Record.shape := by
  refine ⟨fun w => w 0 = 0,fun v => ?_⟩
  change (report (encode e v)).widths 0 = 0 ↔ _
  rw [width_word]; simp [height_zero]

theorem record_zero (e : ℕ) : ReadsZero e (id : Record → Record) := by
  obtain ⟨B,hB⟩ := bits_zero e
  exact ⟨B ∘ Record.bits,hB⟩

def project {γ : Type} (f : Record → γ) (m : (Record → Prop) → ℝ)
    (P : γ → Prop) := m (P ∘ f)

def projectedTV (e h b : ℕ) (f : Record → α) :=
    variation (project f (renewal e h b)) (project f (ordinary e))

variable (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem marginal_upper (f : Record → α) (b : ℕ) (P : α → Prop) :
    |project f (renewal e h b) P - project f (ordinary e) P| ≤ renewalError e h b :=
  renewal_bound he hh b (P ∘ f)

theorem marginal_lower {f : Record → α} (hf : ReadsZero e f) (b : ℕ) :
    renewalError e h b - (Q^h)^2 ≤ projectedTV e h b f := by
  obtain ⟨B,hB⟩ := hf
  have hb : (fun v => (B ∘ f) (original e v)) = (fun v => v = []) :=
    funext fun v => propext (hB v)
  have ht := le_variation (marginal_upper he hh f b) B
  refine le_trans ?_ ((le_abs_self _).trans ht)
  rw [project,project]
  have hu := sub_le_sub_left (share_le he hh b (B ∘ f)) (ordinary e (B ∘ f))
  rw [share,ordinary,hb,Mass.point,Mass.point,pre_nil,post_nil] at hu
  rw [ordinary,hb,Mass.point,pre_nil,renewalError]
  linarith [flat_defect he hh b]

theorem marginal_expansion {f : Record → α} (hf : ReadsZero e f) (b : ℕ) :
    |projectedTV e h b f - leadingWide e * Q^h| ≤ 3 * (Q^h)^2 := by
  have hu : projectedTV e h b f ≤ renewalError e h b :=
    variation_le (marginal_upper he hh f b)
  have hd := marginal_lower he hh hf b
  have hr := abs_le.mp (renewal_rate he hh b)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (Q^h)]

end Levels.Path
