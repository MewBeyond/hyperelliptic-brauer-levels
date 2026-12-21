import Levels.SeriesSum
import Levels.WordPGF
import Levels.UniquePGF
import Levels.Excess

noncomputable section

open Finset

namespace Levels.Digits

open Mat Filter Topology

def subtotal {d : ℕ} (a : Box d) := ∑ i ∈ range d, a.val i

theorem factor_tilt (u z : ℝ) (a : ℕ → ℕ) (d : ℕ) :
    factor (z*u) a d = z^(∑ i ∈ range d, a i) * factor u a d := by
  simp only [factor,mul_assoc,mul_pow,prod_mul_distrib,← Finset.prod_pow_eq_pow_sum]

theorem weight_tilt (u z : ℝ) (a : Space) :
    weight (z*u) a = z^size a * weight u a := by
  rw [weight,factor_tilt,size_eq]; rfl

theorem series_pgf (s : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (series s).pgf size z = aInf (t s) / aInf (z*t s) := by
  rw [Mass.pgf,div_eq_mul_inv,← (infinite ((tvalid s).tilt hz)).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun a => by simp only [series,weight_tilt]; ring

theorem segment_pgf (e h : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (segment e h).pgf subtotal z = A (t e) h / A (z*t e) h := by
  rw [Mass.pgf,div_eq_mul_inv,← (box_sum ((tvalid e).tilt hz) h).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun a => by simp only [segment,subtotal,factor_tilt]; ring

def geometricLaw (e h : ℕ) (B : ℕ → Prop) :=
  ((series (e+2*h)).prod (segment e h)).prob (fun z => B (2*(size z.1+subtotal z.2)))

theorem geometric_sum (e h : ℕ) (B : ℕ → Prop) :
    Path.limitLaw e h B = geometricLaw e h B := by
  apply Mass.pgf_law (μ := Path.pair e h) (ν := (series (e+2*h)).prod (segment e h))
    (f := fun i => Path.size i.1 + Path.size i.2)
    (g := fun z => size z.1 + subtotal z.2) (B := fun n => B (2*n))
  intro z hz
  have hc : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2⟩
  rw [Path.pgf_formula e h hc,Mass.product_pgf _ size _ subtotal hc,
    series_pgf _ hc,segment_pgf _ _ hc]

end Levels.Digits
