import Levels.PathMass

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def up (h : ℕ) (p : Word) := p.map (· + h)

/-- The target part is k+1. There are b+1 occupied columns before v. -/
def fill (k b : ℕ) (p v : Word) : Word :=
  up (k+1) p ++ (List.replicate (b-p.length+1) k ++ v)

def Hit (k i : ℕ) (w : Word) := index w i = k+1 ∧ ∀ j < i, k+1 < index w j

@[simp] theorem fill_nil (k b : ℕ) (v : Word) :
    fill k b [] v = List.replicate (b+1) k ++ v := by simp [fill,up]

@[simp] theorem fill_cons (i k b : ℕ) (p v : Word) :
    fill k (b+1) (i::p) v = (i+(k+1))::fill k b p v := by simp [fill,up]

theorem fill_step (k b : ℕ) (v : Word) :
    fill k (b+1) [] v = k::fill k b [] v := by
  rw [fill_nil,fill_nil,List.replicate_succ,List.cons_append]

theorem fill_head (k b : ℕ) (v : Word) : height (fill k b [] v) = k+1 := by
  rw [fill_nil,List.replicate_succ,List.cons_append,height_cons]

theorem end_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) :
    (fill k b p v).drop b = k::v := by
  induction b generalizing p with
  | zero =>
    obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp
  | succ b ih =>
    cases p with
    | nil => rw [fill_step,List.drop_succ_cons,ih (by simp)]
    | cons i p =>
      simp only [List.length_cons] at hp
      rw [fill_cons,List.drop_succ_cons,ih (by omega)]

theorem index_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) :
    index (fill k b p v) b = k+1 := by rw [index,end_fill k b hp,height_cons]

theorem next_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) (j : ℕ) :
    index (fill k b p v) (b+1+j) = index v j := by
  rw [index,← List.drop_drop,← List.drop_drop,end_fill k b hp,List.drop_succ_cons]
  simp [index]

theorem early_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word)
    {j : ℕ} (hj : j ≤ p.length) :
    index (fill k b p v) j = k+1 + index p j := by
  induction p generalizing b j with
  | nil =>
    obtain rfl : j = 0 := by simpa using hj
    simp only [index_zero,fill_head,height_nil,add_zero]
  | cons i p ih =>
    simp only [List.length_cons] at hp hj
    cases b with
    | zero => omega
    | succ b =>
      rw [fill_cons]
      cases j with
      | zero => simp; omega
      | succ j => rw [index_succ,index_succ,ih b (by omega) (by omega)]

theorem first_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) :
    Hit k p.length (fill k b p v) := by
  constructor
  · rw [early_fill k b hp v le_rfl]
    have h := index_pos p p.length
    omega
  · intro j hj
    rw [early_fill k b hp v hj.le]
    exact Nat.lt_add_of_pos_right ((index_pos p j).mpr hj)

theorem Hit.unique {i j k : ℕ} {w : Word} (hi : Hit k i w) (hj : Hit k j w) : i = j := by
  obtain h|h|h := lt_trichotomy i j
  · exact False.elim ((hj.2 i h).ne hi.1.symm)
  · exact h
  · exact False.elim ((hi.2 j h).ne hj.1.symm)

end Levels.Path
