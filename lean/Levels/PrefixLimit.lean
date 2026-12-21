import Levels.PathsReport
import Levels.Change
import Levels.Distribution

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def seen (e : ℕ) (r : Trace) (n : ℕ) (w : Word) : Prop :=
  ∀ i ≤ n, encode e w i = r i

theorem seen_limit (e : ℕ) (r : Trace) :
    Tendsto (fun n => (pre e).prob (seen e r n)) atTop
      (𝓝 ((pre e).prob (fun w => encode e w = r))) := by
  have hx (w : Word) : ∃ j, encode e w j = r j → encode e w = r := by
    by_cases hw : encode e w = r
    · exact ⟨0,fun _ => hw⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      exact ⟨i,fun h => False.elim (hi h)⟩
  choose f hf using hx
  have ht := (tendsto_const_nhds (x := (pre e).prob (fun w => encode e w = r))).add
    (((pre e).cdf_add f).const_sub 1)
  rw [sub_self,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    exact (pre e).mono fun _ _ hw i _ => congrFun hw i
  · intro n
    have hm := (pre e).total_split (fun w => f w < n+1)
    change (pre e).prob (seen e r n) ≤ _ + (1 - (pre e).prob (fun w => f w < n+1))
    rw [(pre e).split (seen e r n) (fun w => f w < n+1),
      show 1 - (pre e).prob (fun w => f w < n+1) =
        (pre e).prob (fun w => ¬f w < n+1) by linarith only [hm]]
    apply add_le_add
    · exact (pre e).mono fun w _ hw => hf w (hw.1 _ (Nat.le_of_lt_succ hw.2))
    · exact (pre e).mono fun _ _ hw => hw.2

def transitionProduct (r : Trace) (n : ℕ) :=
  ∏ i ∈ range n, law (r i) (r (i+1))

theorem prod_step (r : Trace) (n : ℕ) :
    transitionProduct r (n+1) =
      law (r 0) (r 1) * transitionProduct (fun j => r (j+1)) n := by
  rw [transitionProduct,prod_range_succ',mul_comm]
  rfl

theorem seen_step (e : ℕ) (w : Word) (r : Trace) (n : ℕ) :
    seen e r (n+1) w ↔ e+2*height w = r 0 ∧ seen e (fun i => r (i+1)) n w.tail := by
  have hh (i) : encode e w.tail i = encode e w (i+1) := by cases w <;> simp [encode]
  constructor
  · intro h
    exact ⟨by simpa [encode] using h 0 (Nat.zero_le _),fun i hi =>
      (hh i).trans (h (i+1) (by omega))⟩
  · rintro ⟨h₀,h⟩ (_|i) hi
    · simpa [encode] using h₀
    · rw [← hh]
      exact h i (by omega)

end Levels.Path
