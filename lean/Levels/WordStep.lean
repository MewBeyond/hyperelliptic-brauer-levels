import Levels.Words

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {u : ℝ} (hu : Admissible u)
include hu

theorem cond_cons (d j : ℕ) (l : Word) :
    cond u d (j::l) = state u d (j+1) * cond u (j+1) l := by
  unfold cond
  rw [height_cons,W_head,state,term,gaussian,gate]
  split
  next h =>
    have h1 := Apos hu.lt (j+1)
    have h2 := Dpos (j+1)
    field_simp
  next h => simp

theorem state_sum (d : ℕ) : ∑ j ∈ range (d+1), state u d j = 1 := by
  simp only [state,← mul_sum]
  rw [← series,partition_identity hu,mul_one_div,div_self (Apos hu.lt _).ne']

theorem normalized_state_sum (d : ℕ) :
    A u d + ∑ j ∈ range d, state u d (j+1) = 1 := by
  have he := state_sum hu d
  rwa [sum_range_succ',state_zero,add_comm] at he

theorem state_self_lt {d : ℕ} (hd : 0 < d) : state u d d < 1 := by
  have hn := state_sum hu d
  rw [sum_range_succ] at hn
  have hh : 0 < ∑ j ∈ range d, state u d j := by
    have hb := single_le_sum (f := state u d) (fun j _ => state_nn hu d j) (mem_range.mpr hd)
    rw [state_zero] at hb
    exact (Apos hu.lt _).trans_le hb
  linarith

theorem cond_out {d j : ℕ} (hj : d ≤ j) (l : Word) : cond u d (j::l) = 0 := by
  rw [cond_cons hu,state_out (show d < j+1 by omega),zero_mul]

end Levels.Path
