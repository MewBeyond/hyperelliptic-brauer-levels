import Levels.WholeLaw
import Levels.Samples

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def rebuild (h b : ℕ) (p : Profile) : Report where
  rank := p.rank
  counts a i := table (join h b p) (a+1) i
  widths := join h b p
  logOrder := massLog (join h b p)
  multiplicity d := allTraces (join h b p) (fun u => u = d)

/-- Both residual sequences together with the rank reconstruct the entire
joint output, including the multiplicities of the marked trajectories. -/
theorem restore_output {g h b : ℕ} {A : Twist g} (hg : 2 ≤ g) (ha : A.Good)
    (hw : witnesses A.D (2*h) b) :
    rebuild h b (trim h b A.observe) = A.observe := by
  haveI := (ha.marked 0).finite
  have hm : Antitone A.observe.widths := fun _ _ => width_anti _ _
  have hh := rejoin (r := A.observe) hm ((witness_iff ha.marked hg (2*h) b).mp hw)
  rw [rebuild,hh,ha.observe_eq hg]
  rfl

theorem joint_independence (e h : ℕ) (P Q : Trace → Prop) :
    independent e h (fun z => P z.top ∧ Q z.side) =
      (pre (e+2*h)).prob (fun p => P (fun i => 2*index p i)) *
      (post e h).prob (fun v => Q (fun j => 2*index v j)) :=
  Mass.rectangle _ _ (fun p => P (fun i => 2*index p i))
    (fun v => Q (fun j => 2*index v j))

theorem ideal_rank (e h : ℕ) : independent e h (fun z => z.rank = e) = 1 := by
  simp only [independent,ideal,Mass.all]

end Levels.Path
