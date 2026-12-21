import Levels.Words

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def heads : Unit ⊕ (ℕ × Word) ≃ Word where
  toFun := fun
    | Sum.inl _ => []
    | Sum.inr (j,l) => j::l
  invFun := fun
    | [] => Sum.inl ()
    | j::l => Sum.inr (j,l)
  left_inv := by rintro (⟨⟩|⟨j,l⟩) <;> rfl
  right_inv := by intro l; cases l <;> rfl

theorem sum_heads {f : Word → ℝ} (hf : 0 ≤ f) {d : ℕ}
    (hs : ∀ j, Summable fun l => f (j::l))
    (ho : ∀ j ≥ d, ∀ l, f (j::l) = 0) :
    HasSum f (f [] + ∑ j ∈ range d, ∑' l, f (j::l)) := by
  let r : ℕ × Word → ℝ := fun p => f (p.1::p.2)
  have hr : HasSum (fun j => ∑' l, r (j,l)) (∑ j ∈ range d, ∑' l, f (j::l)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have he : d ≤ j := Nat.le_of_not_lt (mt mem_range.mpr hj)
    simp only [r,ho j he,tsum_zero]
  have ht : Summable r :=
    (summable_prod_of_nonneg (f := r) (fun z => hf _)).mpr ⟨hs,hr.summable⟩
  apply heads.hasSum_iff.mp
  apply HasSum.sum
  · exact (show HasSum (fun _ : Unit => f []) (f []) by
      simp)
  · change HasSum r _
    rw [← hr.tsum_eq,← ht.tsum_prod]
    exact ht.hasSum

end Levels.Path
