import Levels.Transition

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def after (e d : ℕ) (l : Word) : ℝ :=
  List.rec (motive := fun _ => ℕ → ℝ) (fun j => law (e+2*j) e)
    (fun i _ prev j => law (e+2*j) (e+2*(i+1)) * prev (i+1)) l d

theorem after_nil (e d : ℕ) : after e d [] = law (e+2*d) e := rfl

theorem after_cons (e d j : ℕ) (w : Word) :
    after e d (j::w) = law (e+2*d) (e+2*(j+1)) * after e (j+1) w := rfl

def smith (e : ℕ) : Word → ℝ
  | [] => entrance e
  | j :: w => entrance (e+2*(j+1)) * after e (j+1) w

theorem after_eq {e : ℕ} (he : e ≤ 1) (d : ℕ) :
    after e d = cond (t e) d := by
  funext l
  induction l generalizing d with
  | nil =>
    have h := transition he d 0
    simpa [after_nil,state_zero,cond_nil] using h
  | cons j w ih => rw [after_cons,transition he,ih,cond_cons (tvalid _)]

theorem base_cons (u : ℝ) (hu : Admissible u) (j : ℕ) (w : Word) :
    base u (j::w) = (aInf u * blockWeight u (j+1) / (D (j+1) * A u (j+1))) *
      cond u (j+1) w := by
  rw [base,W_head,cond]
  have h1 := Dpos (j+1)
  have h2 := Apos hu.lt (j+1)
  field_simp

theorem smith_eq {e : ℕ} (he : e ≤ 1) :
    smith e = base (t e) := by
  funext l
  cases l with
  | nil => rw [smith,base_nil,(parity_init he).2]
  | cons j w =>
    rw [smith,entrance_expr he,after_eq he,base_cons _ (tvalid e)]

theorem after_normalized {e : ℕ} (he : e ≤ 1) (d : ℕ) :
    HasSum (after e d) 1 := by
  rw [after_eq he]
  exact suffix_sum (tvalid _) _

theorem smith_normalized {e : ℕ} (he : e ≤ 1) : HasSum (smith e) 1 := by
  rw [smith_eq he]
  exact base_sum (tvalid _)

theorem matrix_self (e : ℕ) (he : e ≤ 1) (h : ℕ) :
    state (t e) h h = q (e+2*h) := by rw [← transition he,holding]

end Levels.Path
