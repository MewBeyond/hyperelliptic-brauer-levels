import Levels.Pointwise
import Levels.ProfileResults
import Levels.Shapes

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

/-- Arithmetic input in pointwise form. The normalization and the passage
from a sum on paths to a supremum over events are internal deductions. -/
def L1Estimate {g : ℕ} (F : Family g) (e : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ᶠ H in atTop, (F.sample H).Pointwise e (eta c H)

variable {g e : ℕ} {F : Family g} {c : ℝ}
  (ha : F.Arithmetic) (hs : F.L1Estimate e c)
include ha hs

theorem L1Estimate.events : F.Smith e c (1/2) := by
  refine ⟨hs.1,by norm_num,?_⟩
  filter_upwards [hs.2] with H hS
  rw [one_div,inv_mul_eq_div]
  exact hS.events (ha.on_sample H)

theorem L1Estimate.joint (hg : 2 ≤ g) :
    ∀ᶠ H in atTop, variation (F.sample H).readout (target e) ≤ eta c H / 2 := by
  simpa only [one_div,inv_mul_eq_div] using full_sequence hg ha (hs.events ha)

theorem L1Estimate.profile (hg : 2 ≤ g) {h : ℕ} (hh : 0 < h)
    {b : ℝ → ℕ} (hb : Window b) :
    Tendsto (fun H => (F.sample H).profileTV e h (b H) / t (e+2*h)^(b H)) atTop
      (𝓝 (second (e+2*h) / mainC (e+2*h))) :=
  profile_sharp hg ha (hs.events ha) hh hb

end Levels.Family
