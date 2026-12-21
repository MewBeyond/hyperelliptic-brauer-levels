import Levels.Extinction
import Levels.LiftTrace

noncomputable section

open Finset

namespace Levels

open scoped Classical

/-- Width-only reconstruction for any predicate on infinite trajectories. -/
def traceRec (w : ℕ → ℕ) : ℕ → ℕ → (Trace → Prop) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → (Trace → Prop) → ℕ)
    (fun _ P => if P (fun _ => 1) then 1 else 0)
    (fun _ prev i P => prev (i+1) P +
      (2^w i * prev (i+1) (P ∘ liftTrace i) - 2^w (i+1) * prev (i+2) (P ∘ liftTrace i)))

theorem trace_start (w : Trace) (i : ℕ) (P : Trace → Prop) :
    traceRec w 0 i P = if P (fun _ => 1) then 1 else 0 := rfl

theorem trace_step (w : Trace) (k i : ℕ) (P : Trace → Prop) :
    traceRec w (k+1) i P = traceRec w k (i+1) P +
      (2^w i * traceRec w k (i+1) (P ∘ liftTrace i) -
       2^w (i+1) * traceRec w k (i+2) (P ∘ liftTrace i)) := rfl

variable {G : Type} [AddCommGroup G] [Finite G]

theorem trace_fiber (P : Trace → Prop) (i : ℕ) :
    countAt i (fun x : G => P (trajectory x)) =
      countAt (i+1) (fun x : G => P (trajectory x)) +
      (2^width G i * countAt (i+1) (fun y : G => P (liftTrace i (trajectory y))) -
       2^width G (i+1) * countAt (i+2) (fun y : G => P (liftTrace i (trajectory y)))) := by
  let Q : G → Prop := fun y => P (liftTrace i (trajectory y))
  have h1 := countAt_split (fun x : G => P (trajectory x)) i
  have h2 := countAt_split (fun x : G => Q ((2 : ℕ) • x)) i
  have h3 : number (fun x : G => (x ∈ layer G i ∧ x ∉ layer G (i+1)) ∧ P (trajectory x)) =
      number (fun x : G => (x ∈ layer G i ∧ x ∉ layer G (i+1)) ∧ Q ((2 : ℕ) • x)) := by
    apply number_congr
    intro x
    refine and_congr_right fun ⟨hi,hn⟩ => ?_
    rw [trace_lift hi hn]
  rw [h3] at h1
  rw [double_count, double_count] at h2
  change _ = _ + (2^width G i * countAt (i+1) Q - 2^width G (i+1) * countAt (i+2) Q)
  rw [h1, h2, Nat.add_sub_cancel_left]

theorem trace_rec (p : Primary G) (k i : ℕ) (h : Ends (width G) (i+k))
    (P : Trace → Prop) :
    countAt i (fun x : G => P (trajectory x)) = traceRec (width G) k i P := by
  induction k generalizing i P with
  | zero =>
    rw [p.count_end (h i (by omega)), trace_zero, trace_start]
  | succ k ih =>
    rw [trace_fiber, trace_step, ih (i+1) (fun j hj => h j (by omega)) P]
    have e1 := ih (i+1) (fun j hj => h j (by omega)) (P ∘ liftTrace i)
    have e2 := ih (i+2) (fun j hj => h j (by omega)) (P ∘ liftTrace i)
    rw [← e1, ← e2]
    rfl

def allTraces (w : ℕ → ℕ) (P : Trace → Prop) : ℕ :=
  traceRec w (cutoff w) 0 P - if P (fun _ => 1) then 1 else 0

theorem count_traces (p : Primary G) (P : Trace → Prop) :
    number (fun x : G => x ≠ 0 ∧ P (trajectory x)) = allTraces (width G) P := by
  have h := number_part (fun x : G => P (trajectory x)) (fun x => x = 0)
  have hz : number (fun x : G => P (trajectory x) ∧ x = 0) =
      if P (fun _ => 1) then 1 else 0 := by
    rw [← number_single (P (fun _ => 1)) (0:G)]
    apply number_congr
    intro x
    rw [and_comm]
    exact and_congr_right (fun e => by rw [e, trace_zero])
  rw [hz, ← countAt_zero, trace_rec p _ _ (by simpa using p.cut)] at h
  unfold allTraces
  rw [h, Nat.add_sub_cancel_left]
  exact number_congr (fun x => and_comm)

end Levels
