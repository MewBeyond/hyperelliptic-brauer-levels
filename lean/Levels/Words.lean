import Levels.PartitionIdentity

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- A letter k stores the positive part k+1. The empty word is absorbing. -/
abbrev Word := List ℕ

def height : Word → ℕ
  | [] => 0
  | k :: _ => k+1

def index (l : Word) (b : ℕ) := height (l.drop b)
def size (l : Word) := (l.map Nat.succ).sum

@[simp] theorem height_nil : height [] = 0 := rfl
@[simp] theorem height_cons (j : ℕ) (l : Word) : height (j::l) = j+1 := rfl
@[simp] theorem index_zero (l : Word) : index l 0 = height l := by simp [index]
@[simp] theorem index_nil (b : ℕ) : index [] b = 0 := by simp [index]
@[simp] theorem index_succ (j : ℕ) (l : Word) (b : ℕ) :
    index (j::l) (b+1) = index l b := by simp [index]
@[simp] theorem size_nil : size [] = 0 := rfl
@[simp] theorem size_cons (j : ℕ) (l : Word) :
    size (j::l) = j+1+size l := by simp [size]
@[simp] theorem size_append (l w : Word) : size (l ++ w) = size l + size w := by
  simp [size]
theorem length_le_size (w : Word) : w.length ≤ size w := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.length_cons,size_cons]; omega

theorem index_pos (l : Word) (b : ℕ) : 0 < index l b ↔ b < l.length := by
  induction b generalizing l with
  | zero => cases l <;> simp
  | succ b ih => cases l <;> simp [ih]

def gate (d j : ℕ) := if j ≤ d then 1 / D (d-j) else 0

def W (u : ℝ) : Word → ℝ :=
  List.rec (motive := fun _ => ℝ) 1
    (fun i l prev => blockWeight u (i+1) * gate (i+1) (height l) * prev)

theorem W_empty (u : ℝ) : W u [] = 1 := rfl

theorem W_head (u : ℝ) (i : ℕ) (l : Word) :
    W u (i::l) = blockWeight u (i+1) * gate (i+1) (height l) * W u l := rfl

def cond (u : ℝ) (d : ℕ) (l : Word) :=
  A u d * (D d * gate d (height l)) * W u l

def state (u : ℝ) (d j : ℕ) := A u d * term u d j
def base (u : ℝ) (l : Word) := aInf u * W u l

theorem gate_nn (d j : ℕ) : 0 ≤ gate d j := by
  unfold gate
  split
  · exact (one_div_pos.mpr (Dpos _)).le
  · exact le_rfl

theorem Wnn {u : ℝ} (hu : 0 ≤ u) (l : Word) : 0 ≤ W u l := by
  induction l with
  | nil => simp [W_empty]
  | cons i l ih => exact mul_nonneg (mul_nonneg (block_nn hu _) (gate_nn _ _)) ih

theorem cond_nn {u : ℝ} (hu : Admissible u) (d : ℕ) (l : Word) : 0 ≤ cond u d l :=
  mul_nonneg (mul_nonneg (Apos hu.lt _).le
    (mul_nonneg (Dpos _).le (gate_nn _ _))) (Wnn hu.1 _)

theorem base_nn {u : ℝ} (hu : Admissible u) (l : Word) : 0 ≤ base u l :=
  mul_nonneg (aInf_pos hu).le (Wnn hu.1 _)

theorem base_nil (u : ℝ) : base u [] = aInf u := by simp [base,W_empty]
theorem cond_nil (u : ℝ) (d : ℕ) : cond u d [] = A u d := by
  simp [cond,gate,W_empty,(Dpos _).ne']

theorem state_zero (u : ℝ) (d : ℕ) : state u d 0 = A u d := by simp [state]
theorem state_out {d j : ℕ} (h : d < j) (u : ℝ) : state u d j = 0 := by
  rw [state,term_out h,mul_zero]

theorem state_nn {u : ℝ} (hu : Admissible u) (d j : ℕ) : 0 ≤ state u d j :=
  mul_nonneg (Apos hu.lt _).le (term_nn hu _ _)

end Levels.Path
