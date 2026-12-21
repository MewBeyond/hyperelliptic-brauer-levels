import Levels.Truncation

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {u : ℝ} (hu : Admissible u)

include hu

theorem suffix_eq (d : ℕ) :
    (∑' l, cond u d l) = A u d +
      ∑ j ∈ range d, state u d (j+1) * ∑' l, cond u (j+1) l := by
  have hs : ∀ j, Summable fun l => cond u d (j::l) := by
    intro j
    simp only [cond_cons hu]
    exact (cond_summable hu _).mul_left _
  have hh := sum_heads (cond_nn hu d) (d := d) hs (fun _ hj => cond_out hu hj)
  simpa only [cond_nil,cond_cons hu,tsum_mul_left] using hh.tsum_eq

theorem suffix_total (d : ℕ) : ∑' l, cond u d l = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have h0 := normalized_state_sum hu d
    have he := suffix_eq hu d
    cases d with
    | zero => simpa using he
    | succ d =>
      have h1 := state_self_lt hu (Nat.succ_pos d)
      rw [sum_range_succ] at h0 he
      have ht : ∑ j ∈ range d, state u (d+1) (j+1) * ∑' l, cond u (j+1) l =
          ∑ j ∈ range d, state u (d+1) (j+1) := by
        apply sum_congr rfl
        intro j hj
        rw [ih (j+1) (Nat.succ_lt_succ (mem_range.mp hj)),mul_one]
      rw [ht] at he
      apply mul_left_cancel₀ (sub_pos.mpr h1).ne'
      linarith

theorem suffix_sum (d : ℕ) : HasSum (cond u d) 1 :=
  (suffix_total hu d) ▸ (cond_summable hu d).hasSum

end Levels.Path
