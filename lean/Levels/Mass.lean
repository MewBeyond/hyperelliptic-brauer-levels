import Levels.Half

noncomputable section

open Finset

namespace Levels

open scoped Classical

def pay (P : Prop) (x : ℝ) := if P then x else 0

@[simp] theorem pay_yes {P : Prop} (hp : P) (x : ℝ) : pay P x = x := if_pos hp
@[simp] theorem pay_no {P : Prop} (hp : ¬P) (x : ℝ) : pay P x = 0 := if_neg hp
@[simp] theorem pay_zero (P : Prop) : pay P 0 = 0 := by simp [pay]
theorem pay_nonneg (P : Prop) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pay P x := by
  unfold pay; split <;> first | assumption | exact le_rfl
theorem pay_le (P : Prop) {x : ℝ} (hx : 0 ≤ x) : pay P x ≤ x := by
  unfold pay; split <;> first | assumption | exact le_rfl

structure Mass (α : Type) where
  w : α → ℝ
  nn : ∀ i, 0 ≤ w i
  total : HasSum w 1

namespace Mass
variable {α : Type} (μ : Mass α)

def prob (E : α → Prop) : ℝ := ∑' i, pay (E i) (μ.w i)

theorem summable (E : α → Prop) : Summable fun i => pay (E i) (μ.w i) :=
  .of_nonneg_of_le (fun _ => pay_nonneg _ (μ.nn _)) (fun _ => pay_le _ (μ.nn _))
     μ.total.summable

theorem nn_prob (E : α → Prop) : 0 ≤ μ.prob E :=
  tsum_nonneg fun _ => pay_nonneg _ (μ.nn _)

theorem le_one (E : α → Prop) : μ.prob E ≤ 1 :=
  ((μ.summable E).tsum_le_tsum (fun _ => pay_le _ (μ.nn _)) μ.total.summable).trans_eq
    μ.total.tsum_eq

theorem congr {E F : α → Prop} (h : ∀ i, μ.w i ≠ 0 → (E i ↔ F i)) :
    μ.prob E = μ.prob F := by
  apply tsum_congr
  intro i
  by_cases he : μ.w i = 0
  · simp only [he,pay_zero]
  · exact congrArg (fun P => pay P (μ.w i)) (propext (h i he))

theorem mono {E F : α → Prop} (h : ∀ i, μ.w i ≠ 0 → E i → F i) :
    μ.prob E ≤ μ.prob F := by
  apply (μ.summable E).tsum_le_tsum _ (μ.summable F)
  intro i
  by_cases he : μ.w i = 0
  · simp only [he,pay_zero,le_refl]
  by_cases hi : E i
  · simp only [pay_yes hi,pay_yes (h i he hi),le_refl]
  · rw [pay_no hi]
    exact pay_nonneg _ (μ.nn _)

theorem split (E F : α → Prop) :
    μ.prob E = μ.prob (fun i => E i ∧ F i) + μ.prob (fun i => E i ∧ ¬ F i) := by
  unfold prob
  rw [← (μ.summable _).tsum_add (μ.summable _)]
  apply tsum_congr
  intro i
  by_cases h : F i <;> simp [h,pay]

theorem point (a : α) : μ.prob (fun b => b = a) = μ.w a := by
  rw [prob,tsum_eq_single a (fun i hi => pay_no hi _),pay_yes rfl]

theorem all : μ.prob (fun _ => True) = 1 := by
  simpa [prob,pay] using μ.total.tsum_eq

theorem none {E : α → Prop} (h : ∀ i, μ.w i ≠ 0 → ¬ E i) : μ.prob E = 0 := by
  rw [μ.congr (F := fun _ => False) (fun i hi => iff_false_intro (h i hi))]
  simp [prob,pay]

end Mass

end Levels
