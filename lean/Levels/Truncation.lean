import Levels.HeadSum
import Levels.WordStep

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def trunc (u : ℝ) (k d : ℕ) (l : Word) : ℝ := if l.length ≤ k then cond u d l else 0

variable {u : ℝ} (hu : Admissible u)
include hu

theorem trunc_nn (k d) : 0 ≤ trunc u k d := by
  intro l
  unfold trunc
  split
  · exact cond_nn hu _ _
  · exact le_rfl

theorem trunc_step (k d j : ℕ) (l : Word) :
    trunc u (k+1) d (j::l) = state u d (j+1) * trunc u k (j+1) l := by
  simp only [trunc,List.length_cons,Nat.succ_le_succ_iff,cond_cons hu]
  split <;> simp

theorem trunc_bounded (k d : ℕ) :
    Summable (trunc u k d) ∧ (∑' l, trunc u k d l) ≤ 1 := by
  induction k generalizing d with
  | zero =>
    have hs := sum_heads (trunc_nn hu 0 d) (d := 0)
      (fun i => by simp [trunc]; exact summable_zero) (by intros; simp [trunc])
    have he := Aanti hu.1 hu.lt (Nat.zero_le d)
    rw [Azero] at he
    refine ⟨hs.summable,?_⟩
    rw [hs.tsum_eq]
    simpa [trunc,cond_nil] using he
  | succ k ih =>
    have hsum (j : ℕ) : Summable fun l => trunc u (k+1) d (j::l) := by
      simp only [trunc_step hu]
      exact (ih (j+1)).1.mul_left _
    have hs := sum_heads (trunc_nn hu (k+1) d) (d := d) hsum (by
      intro j hj l
      rw [trunc_step hu,state_out (show d < j+1 by omega),zero_mul])
    refine ⟨hs.summable,?_⟩
    rw [hs.tsum_eq,show trunc u (k+1) d [] = A u d by simp [trunc,cond_nil]]
    apply le_trans _ (normalized_state_sum hu d).le
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j _
    simp only [trunc_step hu,tsum_mul_left]
    exact mul_le_of_le_one_right (state_nn hu _ _) (ih _).2

theorem cond_summable (d : ℕ) : Summable (cond u d) := by
  apply summable_of_sum_le (cond_nn hu d) (c := 1)
  intro S
  let k := S.sup List.length
  have he : ∑ l ∈ S, cond u d l = ∑ l ∈ S, trunc u k d l := by
    apply sum_congr rfl
    intro l hl
    exact (if_pos (show l.length ≤ k from le_sup hl)).symm
  rw [he]
  exact (Summable.sum_le_tsum S (fun l _ => trunc_nn hu k d l)
    (trunc_bounded hu k d).1).trans (trunc_bounded hu k d).2

end Levels.Path
