import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

open Finset

namespace Levels

abbrev Values := AddCircle (1 : ℚ)

def unitValue (d : ℕ) : Values := ((1 / (d : ℚ) : ℚ) : Values)

theorem unit_order {d : ℕ} (hd : 0 < d) : addOrderOf (unitValue d) = d := by
  letI : Fact ((0 : ℚ) < 1) := ⟨zero_lt_one⟩
  simpa [unitValue] using AddCircle.addOrderOf_div_of_gcd_eq_one
    (p := (1 : ℚ)) (m := 1) hd (by simp)

theorem value_span {d : ℕ} (hd : 0 < d) (z : Values) :
    d • z = 0 ↔ ∃ j < d, j • unitValue d = z := by
  letI : Fact ((0 : ℚ) < 1) := ⟨zero_lt_one⟩
  rw [AddCircle.nsmul_eq_zero_iff hd]
  simp only [unitValue, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div, mul_one]

end Levels
