import Levels.Change

noncomputable section

open Finset

namespace Levels

namespace Mass

/-- A mass comparison by an injection constructed on the support alone. -/
theorem embed {α β : Type} (μ : Mass α) (ν : Mass β)
    (E : α → Prop) (P : β → Prop) (f : β → α) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, μ.w i ≠ 0 → E i → ∃ z, f z = i ∧ P z ∧ μ.w i ≤ c * ν.w z) :
    μ.prob E ≤ c * ν.prob P := by
  let a := fun i => pay (E i) (μ.w i)
  let S := Function.support a
  have hi (i : S) : ∃ z, f z = i.val ∧ P z ∧ μ.w i.val ≤ c * ν.w z := by
    obtain ⟨he,hw⟩ := pay_ne (show a i.val ≠ 0 from i.property)
    exact h i hw he
  choose g hg hp hm using hi
  have hginj : Function.Injective g := by
    intro i j hij
    exact Subtype.ext ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
  have ht : ∑' i : S, a i.val = μ.prob E :=
    Subtype.val_injective.tsum_eq (fun i hw => ⟨⟨i,hw⟩,rfl⟩)
  rw [← ht,prob,← tsum_mul_left]
  apply Summable.tsum_le_tsum_of_inj g hginj
    (fun j _ => mul_nonneg hc (pay_nonneg (P j) (ν.nn j))) _ ((μ.summable E).subtype S)
    ((ν.summable P).mul_left c)
  intro i
  rw [pay_yes (hp i)]
  exact (pay_le _ (μ.nn _)).trans (hm i)

end Mass

end Levels
