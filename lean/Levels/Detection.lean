import Levels.LocalLift

noncomputable section

open Finset

namespace Levels.Site

variable {G : Type} [AddCommGroup G] {g : ℕ} {D : Site G g} {x : G}

/-- Inputs for one marked class. The genus restriction is an argument of the theorems. -/
structure Inputs (D : Site G g) (x : G) : Prop where
  primary : Primary G
  finite : Finite G
  points : Nonempty D.Adele
  geometric : D.geometry.Exact
  pic : D.Picard x
  alt : Alternating D.ct
  manin : D.Comparison x
  subgroup : D.Creutz
  realized : D.Realizes x

variable (h : D.Inputs x) (hg : 2 ≤ g)
include h hg

theorem annihilated {b : ℕ} {z : D.B} (hz : z ∈ D.bracket (2^b)) (hl : z ∈ D.LC)
    (p : D.Adele) : trajectory x b • D.eval p z = 0 := by
  obtain ⟨hm,η,c,he,hc⟩ := h.pic.lift h.primary hz hl
    (h.pic.bracket_albanese hg h.geometric hz)
  have hv := eval_annihilator h.alt hc
  rcases h.manin ⟨z,hm⟩ η hl he p with hp | hp
  · exact (congrArg (fun v => trajectory x b • v) hp).trans hv
  · change D.eval p z = -D.ct x η at hp
    rw [hp, smul_neg, hv, neg_zero]

theorem image (b : ℕ) (p : D.Adele) (v : Values) :
    (∃ z ∈ D.bracket (2^b), z ∈ D.LC ∧ D.eval p z = v) ↔
    trajectory x b • v = 0 := by
  letI := h.finite
  constructor
  · rintro ⟨z,hz,hl,rfl⟩
    exact annihilated h hg hz hl p
  · intro hv
    obtain ⟨z,hz,hl,he⟩ := h.realized b
    obtain ⟨j,_,hj⟩ := (value_span (residue_order_pos (2^b) x) v).mp hv
    exact ⟨j • z, (D.bracket _).nsmul_mem hz j, D.LC.nsmul_mem hl j, by
      rw [map_nsmul, he]; exact hj⟩

theorem image_exact (b : ℕ) (p : D.Adele) :
    Set.range (fun z : ↥(D.bracket (2^b) ⊓ D.LC) => D.eval p z.val) =
      {v | ∃ j < trajectory x b, j • unitValue (trajectory x b) = v} := by
  letI := h.finite
  ext v
  change (∃ z : ↥(D.bracket (2^b) ⊓ D.LC), D.eval p z.val = v) ↔ ∃ j < _, _ = v
  rw [← value_span (residue_order_pos (2^b) x), ← image h hg b p]
  constructor
  · rintro ⟨⟨z,hz,hl⟩,he⟩
    exact ⟨z,hz,hl,he⟩
  · rintro ⟨z,hz,hl,he⟩
    exact ⟨⟨z,hz,hl⟩,he⟩

theorem full_test (b : ℕ) : D.Survives b ↔ x ∈ layer G b := by
  letI := h.finite
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨z,hz,_,he⟩ := h.realized b
    exact (unit_zero_iff _ x).mp ((he p).symm.trans (hp z hz))
  · intro hx
    by_contra hn
    have ha : ∀ z ∈ D.bracket (2^b), D.Albanese z :=
      fun _ hz => h.pic.bracket_albanese hg h.geometric hz
    obtain ⟨z,hz,hl,ho⟩ := h.subgroup _ ha hn
    obtain ⟨p⟩ := h.points
    have he := annihilated h hg hz hl p
    apply ho p
    rwa [show trajectory x b = 1 from residue_one.mpr hx, one_smul] at he

end Levels.Site
