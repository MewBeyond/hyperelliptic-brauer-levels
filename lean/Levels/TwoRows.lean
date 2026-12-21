import Levels.Binary

noncomputable section

open Finset

namespace Levels

variable {V : Type} [AddCommGroup V] [Module Bit V]

def rows (d e : V →ₗ[Bit] Bit) : Bit × Bit →ₗ[Bit] (V →ₗ[Bit] Bit) where
  toFun z := z.1 • d + z.2 • e
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add, smul_smul]

theorem two_rows (B : Forms V) (d e : V →ₗ[Bit] Bit)
    (h : ∀ x y, B x y = d x * e y + e x * d y) :
    Module.finrank Bit (LinearMap.range B) ≤ 2 := by
  have hr : LinearMap.range B ≤ LinearMap.range (rows d e) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(e x, d x), ?_⟩
    ext y
    simp [rows, h, add_comm]
  have ht := Submodule.finrank_mono hr
  apply ht.trans
  apply (LinearMap.finrank_range_le (rows d e)).trans
  simp [Module.finrank_prod]

end Levels
