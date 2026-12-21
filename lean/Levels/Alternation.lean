import Levels.Orders
import Levels.Values

noncomputable section

open Finset

namespace Levels

variable {G : Type} [AddCommGroup G]

abbrev Pairing (G : Type) [AddCommGroup G] := G →+ G →+ Values

def Alternating (p : Pairing G) : Prop := ∀ x, p x x = 0

theorem eval_annihilator {p : Pairing G} (ha : Alternating p)
    {n : ℕ} {c : ℤ} {x z : G} (h : n • z = c • x) :
    residueOrder n x • p x z = 0 := by
  obtain ⟨y, hy⟩ := mem_mult.mp (residue_dvd.mp (dvd_refl (residueOrder n x)))
  have hdiv : (residueOrder n x : ℤ) ∣ c := residue_dvd_int.mpr
    (mem_mult.mpr ⟨z, h⟩)
  obtain ⟨m, rfl⟩ := hdiv
  have hmx : ((residueOrder n x : ℤ) * m) • x = m • n • y := by
    rw [mul_comm, mul_smul, natCast_zsmul, hy]
  calc
    residueOrder n x • p x z = p (residueOrder n x • x) z := by
      rw [map_nsmul, AddMonoidHom.nsmul_apply]
    _ = p y (n • z) := by rw [← hy, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]
    _ = 0 := by rw [h, hmx, map_zsmul, map_nsmul, ha, smul_zero, smul_zero]

theorem unit_zero_iff [Finite G] (n : ℕ) (x : G) :
    unitValue (residueOrder n x) = 0 ↔ x ∈ multiples G n := by
  rw [← order_one, unit_order (residue_order_pos n x), residue_one]

end Levels
