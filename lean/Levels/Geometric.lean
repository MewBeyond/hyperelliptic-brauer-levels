import Levels.Transport

noncomputable section

open Finset

namespace Levels

open Roots

/-- The two geometric actions in one choice of origin. The permutation
uses the inverse convention for pullback of a form. -/
structure Geometry (g : ℕ) (Γ T L : Type) [AddCommGroup T] [AddCommGroup L] where
  perm : Γ → Equiv.Perm (Letter g)
  repr : Forms (Point g) →+ L
  original : Γ → L →+ L
  torsor : Γ → L →+ L
  shift : Γ → T
  translate : Transport T (TwoKernel L)

variable {g : ℕ} {Γ T L : Type} [AddCommGroup T] [AddCommGroup L]

/-- Explicit geometric Kummer data before any invariant calculation.
Only the restriction of the representation to alternating forms is used. -/
structure Geometry.Exact (D : Geometry g Γ T L) : Prop where
  full : Function.Surjective D.perm
  points : Divisible T
  finiteTwo : Finite (TwoKernel L)
  origin : ∀ a (z : TwoKernel L),
    D.torsor a z.val = (D.translate.act (D.shift a)
      ⟨D.original a z.val, by rw [← map_nsmul, z.property, map_zero]⟩).val
  lift : ∀ z : L, (2 : ℕ) • z = 0 → ∃ B, Alt B ∧ D.repr B = z
  line : ∀ B, Alt B → (D.repr B = 0 ↔ ∃ c : Bit, B = c • weil g)
  pullback : ∀ a B, Alt B → D.repr (changeForm (D.perm a) B) =
    D.original a (D.repr B) + D.repr B

theorem Geometry.Exact.no_two {D : Geometry g Γ T L} (h : D.Exact)
    (hg : 2 ≤ g) (z : L) (hz : (2 : ℕ) • z = 0) (hf : ∀ a, D.torsor a z = z) :
    z = 0 := by
  letI := h.finiteTwo
  obtain ⟨B, hb, hB⟩ := h.lift z hz
  rw [← hB, (h.line B hb)]
  apply invariant_zero hg hb
  intro σ
  obtain ⟨a, rfl⟩ := h.full σ
  have H := h.origin a ⟨z, hz⟩
  rw [D.translate.fixed h.points] at H
  change D.torsor a z = D.original a z at H
  have ha : Alt (changeForm (D.perm a) B) := by
    intro x
    change B _ _ + B x x = 0
    rw [hb, hb, add_zero]
  rw [← h.line _ ha, h.pullback _ _ hb, hB, ← H, hf, ← two_nsmul, hz]

theorem Geometry.Exact.vanishing {D : Geometry g Γ T L} (h : D.Exact)
    (hg : 2 ≤ g) (b : ℕ) (z : L) (hz : (2^b : ℕ) • z = 0)
    (hf : ∀ a, D.torsor a z = z) : z = 0 :=
  fixed_doubling D.torsor (h.no_two hg) b z hz hf

end Levels
