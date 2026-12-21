import Levels.ProductMass

noncomputable section

open Finset

namespace Levels

theorem pay_ne {P : Prop} {x : ℝ} (h : pay P x ≠ 0) : P ∧ x ≠ 0 := by
  by_cases hp : P
  · exact ⟨hp,fun hx => h (by rw [hx,pay_zero])⟩
  · exact False.elim (h (pay_no hp x))

namespace Mass

variable {α β : Type} (μ : Mass α) (ν : Mass β)

theorem push (D : α → Prop) (R : β → Prop) (f : α → β) (c : ℝ)
    (hi : ∀ i j, D i → D j → f i = f j → i = j)
    (ho : ∀ j, ν.w j ≠ 0 → R j → ∃ i, D i ∧ f i = j)
    (hf : ∀ i, D i → R (f i) ∧ ν.w (f i) = c * μ.w i)
    (P : β → Prop) :
    ν.prob (fun j => R j ∧ P j) = c * μ.prob (fun i => D i ∧ P (f i)) := by
  let a := fun i => c * pay (D i ∧ P (f i)) (μ.w i)
  let b := fun j => pay (R j ∧ P j) (ν.w j)
  let m : Function.support a → β := fun x => f x.val
  have hm (x : Function.support a) : D x.val :=
    (pay_ne (right_ne_zero_of_mul (show a x.val ≠ 0 from x.property))).1.1
  have hba (i) (hd : D i) : b (f i) = a i := by
    obtain ⟨hr,hw⟩ := hf i hd
    by_cases h : P (f i) <;> simp [a,b,hr,hd,hw,h,pay]
  have ht : HasSum a (c * μ.prob (fun i => D i ∧ P (f i))) :=
    (μ.summable _).hasSum.mul_left c
  refine ((hasSum_iff_hasSum_of_ne_zero_bij (f := b) m ?_ ?_
    (fun x => hba x (hm x))).mpr ht).tsum_eq
  · exact fun i j hij => Subtype.ext (hi i j (hm i) (hm j) hij)
  · intro j hj
    obtain ⟨⟨hr,_⟩,hw⟩ := pay_ne (show b j ≠ 0 from hj)
    obtain ⟨i,hd,rfl⟩ := ho j hw hr
    exact ⟨⟨i,show a i ≠ 0 by rw [← hba i hd]; exact hj⟩,rfl⟩

theorem tail (f : α → ℕ) (k : ℕ) (E : α → Prop) :
    HasSum (fun i => μ.prob (fun w => E w ∧ f w = k+i))
      (μ.prob (fun w => E w ∧ k ≤ f w)) := by
  have hf := μ.sum_of_fibers (fun w => f w - k) (fun w => E w ∧ k ≤ f w)
  convert hf using 1
  funext j
  apply μ.congr
  intro w _
  exact ⟨fun h => ⟨⟨h.1,by omega⟩,by omega⟩,fun h => ⟨h.1.1,by omega⟩⟩

theorem tail_all (f : α → ℕ) (k : ℕ) :
    HasSum (fun i => μ.prob (fun w => f w = k+i))
      (μ.prob (fun w => k ≤ f w)) := by
  simpa only [true_and] using μ.tail f k (fun _ => True)

theorem total_split (E : α → Prop) :
    μ.prob E + μ.prob (fun w => ¬ E w) = 1 := by
  simpa only [true_and,μ.all] using (μ.split (fun _ => True) E).symm

end Mass

end Levels
