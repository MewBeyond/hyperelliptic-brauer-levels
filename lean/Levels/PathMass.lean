import Levels.ProductMass
import Levels.SmithPaths

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- For s above the parity boundary this will be a tilted prefix law. -/
def pre (s : ℕ) : Mass Word where
  w := base (t s)
  nn := base_nn (tvalid _)
  total := base_sum (tvalid _)

def post (e h : ℕ) : Mass Word where
  w := cond (t e) h
  nn := cond_nn (tvalid _) _
  total := suffix_sum (tvalid _) _

def model (e : ℕ) (he : e ≤ 1) : Mass Word where
  w := smith e
  nn := by rw [smith_eq he]; exact base_nn (tvalid _)
  total := smith_normalized he

theorem model_eq {e : ℕ} (he : e ≤ 1) : model e he = pre e := by
  simp only [model,pre,smith_eq he]

theorem pre_nil (s : ℕ) : (pre s).w [] = aInf (t s) := base_nil _
theorem post_nil (e h : ℕ) : (post e h).w [] = A (t e) h := cond_nil _ _

theorem pre_cons {e : ℕ} (he : e ≤ 1) (j : ℕ) (l : Word) :
    (pre e).w (j::l) = entrance (e+2*(j+1)) * (post e (j+1)).w l := by
  rw [entrance_expr he]
  exact base_cons _ (tvalid _) _ _

theorem post_cons {e : ℕ} (he : e ≤ 1) (d j : ℕ) (l : Word) :
    (post e d).w (j::l) = law (e+2*d) (e+2*(j+1)) * (post e (j+1)).w l := by
  rw [transition he]
  exact cond_cons (tvalid _) _ _ _

theorem sorted {u : ℝ} {l : Word} (hl : W u l ≠ 0) : Antitone (index l) := by
  induction l with
  | nil => intro i j _; simp
  | cons j l ih =>
    rw [W_head] at hl
    have hh : height l ≤ j+1 := by
      by_contra hn
      simp [gate,hn] at hl
    have ht := ih (right_ne_zero_of_mul hl)
    rintro (_|a) (_|b) hab
    · exact le_rfl
    · simp only [index_succ,index_zero,height_cons]
      exact (show index l b ≤ height l by simpa using ht (Nat.zero_le b)).trans hh
    · omega
    · simp only [index_succ]
      exact ht (by omega)

theorem pre_sorted {s : ℕ} {l : Word} (hl : (pre s).w l ≠ 0) : Antitone (index l) :=
  sorted (u := t s) (right_ne_zero_of_mul hl)

theorem post_sorted {e h : ℕ} {l : Word} (hl : (post e h).w l ≠ 0) :
    Antitone (index l) ∧ height l ≤ h := by
  refine ⟨sorted (u := t e) (right_ne_zero_of_mul hl),?_⟩
  by_contra hn
  simp [post,cond,gate,hn] at hl

end Levels.Path
