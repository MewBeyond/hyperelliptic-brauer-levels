import Levels.Mass

noncomputable section

open Finset

namespace Levels

open scoped Classical

theorem prod_sum {α β : Type} {f : α × β → ℝ} (hn : 0 ≤ f)
    (hf : ∀ i, Summable fun j => f (i,j))
    {a : ℝ} (hs : HasSum (fun i => ∑' j, f (i,j)) a) : HasSum f a := by
  have h := (summable_prod_of_nonneg hn).mpr ⟨hf,hs.summable⟩
  rw [← hs.tsum_eq,← h.tsum_prod]
  exact h.hasSum

namespace Mass

variable {α β : Type} (μ : Mass α) (ν : Mass β)

def prod : Mass (α × β) where
  w z := μ.w z.1 * ν.w z.2
  nn _ := mul_nonneg (μ.nn _) (ν.nn _)
  total := by
    apply prod_sum (fun _ => mul_nonneg (μ.nn _) (ν.nn _))
    · exact fun i => ν.total.summable.mul_left (μ.w i)
    simp only [tsum_mul_left,ν.total.tsum_eq,mul_one]
    exact μ.total

theorem rectangle (E : α → Prop) (F : β → Prop) :
    (μ.prod ν).prob (fun z => E z.1 ∧ F z.2) = μ.prob E * ν.prob F := by
  have hp : ∀ i j, pay (E i ∧ F j) (μ.w i * ν.w j) =
      pay (E i) (μ.w i) * pay (F j) (ν.w j) := by
    intro i j
    by_cases he : E i <;> by_cases hf : F j <;> simp [he,hf,pay]
  rw [prob,((μ.prod ν).summable _).tsum_prod]
  change (∑' i, ∑' j, pay (E i ∧ F j) (μ.w i * ν.w j)) = _
  simp only [hp,tsum_mul_left,tsum_mul_right,prob]

theorem left (E : α → Prop) :
    (μ.prod ν).prob (fun z => E z.1) = μ.prob E := by
  simpa [ν.all] using μ.rectangle ν E (fun _ => True)

theorem right (F : β → Prop) :
    (μ.prod ν).prob (fun z => F z.2) = ν.prob F := by
  simpa [μ.all] using μ.rectangle ν (fun _ => True) F

theorem sum_of_fibers (f : α → β) (E : α → Prop) :
    HasSum (fun j => μ.prob (fun i => E i ∧ f i = j)) (μ.prob E) := by
  let r : α × β → ℝ := fun p => pay (E p.1 ∧ f p.1 = p.2) (μ.w p.1)
  have hh (i : α) : HasSum (fun j => r (i,j)) (pay (E i) (μ.w i)) := by
    have ht := hasSum_ite_eq (f i) (pay (E i) (μ.w i))
    convert ht using 1
    funext j
    by_cases h : f i = j
    · subst j; simp [r,pay]
    · simp [h,Ne.symm h,r,pay]
  have he : HasSum r (μ.prob E) := by
    apply prod_sum (f := r) (fun p => pay_nonneg _ (μ.nn p.1)) (fun i => (hh i).summable)
    simp only [fun i => (hh i).tsum_eq]
    exact (μ.summable E).hasSum
  have ht := (Equiv.prodComm β α).hasSum_iff.mpr he
  exact ht.prod_fiberwise fun j => (μ.summable fun i => E i ∧ f i = j).hasSum

end Mass

end Levels
