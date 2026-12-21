import Levels.RankStep

noncomputable section

open Finset

namespace Levels

open scoped Classical

def StableAt (r : Trace) (a : ℕ) : Prop := ∃ e, ∀ i ≥ e, r i = a

def stable (r : Trace) : ℕ :=
  if h : ∃ a, StableAt r a then h.choose else 0

theorem StableAt.stable_eq {r : Trace} {a : ℕ} (h : StableAt r a) :
    stable r = a := by
  have ex : ∃ a, StableAt r a := ⟨a,h⟩
  rw [stable, dif_pos ex]
  obtain ⟨i,hi⟩ := ex.choose_spec
  obtain ⟨j,hj⟩ := h
  exact (hi (max i j) (le_max_left _ _)).symm.trans (hj _ (le_max_right _ _))

def columns (r : Trace) : Trace := fun b => r b - stable r

/-- Multiplicity of every trajectory is retained. The table uses a+1 as period exponent. -/
structure Report where
  rank : ℕ
  counts : ℕ → ℕ → ℕ
  widths : Trace
  logOrder : ℕ
  multiplicity : Trace → ℕ

def report (r : Trace) : Report where
  rank := stable r
  counts a b := table (columns r) (a+1) b
  widths := columns r
  logOrder := massLog (columns r)
  multiplicity d := allTraces (columns r) (fun u => u = d)

/-- All objects associated to a single character. -/
structure Twist (g : ℕ) where
  G : Type
  [groupG : AddCommGroup G]
  D : Marked G g
  K : Kummer G

attribute [instance] Twist.groupG

namespace Twist

variable {g : ℕ}

def observe (A : Twist g) : Report where
  rank := A.K.rank
  counts a b := survivors A.D (a+1) b
  widths := width A.G
  logOrder := Nat.log 2 (Nat.card A.G)
  multiplicity d := number (fun x : A.G => x ≠ 0 ∧ trajectory x = d)

structure Good (A : Twist g) : Prop where
  marked : valid A.D
  duality : Separates (A.D 0).ct
  kummer : A.K.Exact

variable {A : Twist g} (h : A.Good)
include h

theorem Good.stable : Levels.stable A.K.ranks = A.K.rank := by
  letI := (h.marked 0).finite
  exact StableAt.stable_eq (h.kummer.rank_infty (h.marked 0).primary)

theorem Good.columns_eq : columns A.K.ranks = width A.G := by
  letI := (h.marked 0).finite
  funext b
  rw [columns,h.stable,h.kummer.rank,Nat.add_sub_cancel_left]

theorem Good.observe_eq (hg : 2 ≤ g) : A.observe = report A.K.ranks := by
  letI := (h.marked 0).finite
  have hp := (h.marked 0).primary
  unfold observe report
  rw [h.stable,h.columns_eq,hp.log_size]
  congr 1
  · exact funext fun a => funext fun b =>
      table_exact h.marked hg (a+1) b (Nat.succ_pos a)
  · exact funext fun d => count_traces hp (fun u => u = d)

end Twist

end Levels
