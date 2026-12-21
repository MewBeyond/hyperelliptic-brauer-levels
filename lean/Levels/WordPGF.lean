import Levels.Transforms
import Levels.Cut

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem W_tilt (u z : ℝ) (l : Word) : W (z*u) l = z^size l * W u l := by
  induction l with
  | nil => simp [W_empty]
  | cons i l ih =>
    simp only [W_head,blockWeight,size_cons,pow_add z,mul_pow,ih]
    ring

theorem pre_pgf (s : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (pre s).pgf size z = aInf (t s) / aInf (z*t s) := by
  have ht := ((base_sum ((tvalid s).tilt hz)).mul_left
    (aInf (t s) / aInf (z*t s))).tsum_eq
  rw [mul_one] at ht
  rw [Mass.pgf,← ht]
  apply tsum_congr
  intro l
  simp only [pre,base,W_tilt]
  have hp := aInf_pos ((tvalid s).tilt hz)
  field_simp

theorem post_pgf (e h : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (post e h).pgf size z = A (t e) h / A (z*t e) h := by
  have ht := ((suffix_sum ((tvalid e).tilt hz) h).mul_left
    (A (t e) h / A (z*t e) h)).tsum_eq
  rw [mul_one] at ht
  rw [Mass.pgf,← ht]
  apply tsum_congr
  intro l
  simp only [post,cond,W_tilt]
  have hp := Apos ((tvalid e).tilt hz).lt h
  field_simp

theorem pgf_formula (e h : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (pair e h).pgf (fun i => size i.1 + size i.2) z =
      aInf (t (e+2*h)) / aInf (z*t (e+2*h)) * (A (t e) h / A (z*t e) h) := by
  rw [pair,Mass.product_pgf _ size _ size hz,pre_pgf _ hz,post_pgf _ _ hz]

end Levels.Path
