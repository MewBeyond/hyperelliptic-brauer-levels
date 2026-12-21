import Levels.Brauer

noncomputable section

open Finset

namespace Levels

def Primary (G : Type) [AddCommGroup G] : Prop :=
  ∀ x : G, ∃ e : ℕ, (2^e : ℕ) • x = 0

variable {G : Type} [AddCommGroup G] {g : ℕ} {D : Site G g} {x : G}

theorem Site.Picard.all_edges (h : D.Picard x) (y : D.Y) :
    y ∈ D.includeH.range :=
  h.picExact y (finite_character _ (h.nsAdd y) (h.continuous y))

theorem Site.Picard.bracket_albanese (h : D.Picard x) (hg : 2 ≤ g)
    (he : D.geometry.Exact) {b : ℕ} {z : D.B} (hz : z ∈ D.bracket (2^b)) :
    D.Albanese z := by
  have ht := (D.mem_bracket.mp hz)
  have ha : z ∈ D.restrict.ker := by
    apply he.vanishing hg b _ _ (h.galois z)
    rw [← map_nsmul, ht, map_zero]
  exact ⟨ha, h.all_edges _⟩

theorem Site.Picard.vanish_local (h : D.Picard x) (v : D.W) (u : D.Hv v)
    (hu : D.inc v u = 0) : u = 0 := by
  obtain ⟨k, rfl⟩ := h.localExact v u hu
  calc
    D.boundary v k = D.boundary v (k • (1 : ℤ)) := by simp
    _ = 0 := by rw [map_zsmul, h.theta, smul_zero]

theorem Site.Picard.lift (h : D.Picard x) (hp : Primary G)
    {b : ℕ} {z : D.B} (hz : z ∈ D.bracket (2^b)) (hl : z ∈ D.LC)
    (ha : D.Albanese z) :
    ∃ (hm : z ∈ D.restrict.ker) (η : G) (c : ℤ),
      D.includeH (D.includeG η) = D.edge ⟨z,hm⟩ ∧ (2^b : ℕ) • η = c • x := by
  obtain ⟨hm,u,hu⟩ := ha
  have ht : (2^b : ℕ) • (⟨z,hm⟩ : D.restrict.ker) = 0 :=
    Subtype.ext (D.mem_bracket.mp hz)
  have h0 : D.includeH ((2^b : ℕ) • u) = 0 := by
    rw [map_nsmul, hu, ← map_nsmul, ht, map_zero]
  obtain ⟨c, hc⟩ := h.globalExact _ h0
  have hr : ∀ v, D.resH v u = 0 := by
    intro v
    apply h.vanish_local
    rw [h.naturality, hu]
    exact h.constant v _ hl
  obtain ⟨k,hk⟩ := hp x
  have hu' : (2^(k+b) : ℕ) • u = 0 := by
    rw [pow_add, mul_smul, hc, smul_comm, ← map_nsmul, hk, map_zero, smul_zero]
  obtain ⟨η,rfl⟩ := h.locallyTrivial u hr ⟨k+b,hu'⟩
  refine ⟨hm,η,c,hu,h.inject ?_⟩
  rw [map_nsmul, map_zsmul, hc]

end Levels
