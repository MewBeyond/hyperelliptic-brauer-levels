import Levels.Variation

noncomputable section

namespace Levels.Mass

open Path

variable {α : Type} {μ ν : Mass α} {z : α}
  (hl : μ.w z ≤ ν.w z) (hu : ∀ i, i ≠ z → ν.w i ≤ μ.w i)

include hl hu

theorem deficit_ub (E : α → Prop) :
    ν.prob E - μ.prob E ≤ ν.w z - μ.w z := by
  have hx : ν.prob (fun i => E i ∧ ¬i = z) ≤ μ.prob (fun i => E i ∧ ¬i = z) := by
    apply (ν.summable _).tsum_le_tsum _ (μ.summable _)
    intro i
    by_cases he : E i ∧ ¬i = z
    · rw [pay_yes he,pay_yes he]
      exact hu i he.2
    rw [pay_no he,pay_no he]
  rw [μ.split E (fun i => i = z),ν.split E (fun i => i = z)]
  by_cases he : E z
  · have h (m : Mass α) : m.prob (fun i => E i ∧ i = z) = m.w z := by
      rw [← m.point z]
      exact m.congr fun i _ => ⟨And.right,fun hi => ⟨hi.symm ▸ he,hi⟩⟩
    rw [h,h]
    linarith only [hx]
  · have h (m : Mass α) : m.prob (fun i => E i ∧ i = z) = 0 :=
      m.none fun _ _ hp => he (hp.2 ▸ hp.1)
    rw [h,h]
    linarith only [hx,hl]

theorem deficit_bound (E : α → Prop) :
    |μ.prob E - ν.prob E| ≤ ν.w z - μ.w z := by
  apply abs_le.mpr
  constructor
  · linarith only [deficit_ub hl hu E]
  · linarith only [deficit_ub hl hu (fun i => ¬ E i),μ.total_split E,ν.total_split E]

theorem single_deficit : variation μ.prob ν.prob = ν.w z - μ.w z := by
  apply le_antisymm (variation_le (deficit_bound hl hu))
  have hx := le_variation (deficit_bound hl hu) (fun i => i = z)
  rw [μ.point,ν.point] at hx
  exact (neg_sub _ _).symm.le.trans ((neg_le_abs _).trans hx)

end Levels.Mass
