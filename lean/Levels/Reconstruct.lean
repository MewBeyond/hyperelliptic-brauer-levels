import Levels.LayerBasis

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G U : Type} [AddCommGroup G] [AddCommGroup U] {d : ℕ}

def ontoLayer (f : U →+ G) (b : ℕ) :=
  ∀ x ∈ layer G b, ∃ z, (2^b : ℕ) • f z = x

theorem down_one (f : U →+ G) (b : ℕ)
    (h : ∀ x ∈ slice G b, ∃ y ∈ slice G (b+1), ∃ z, y + (2^b : ℕ) • f z = x)
    (hu : ontoLayer f (b+1)) : ontoLayer f b := by
  intro x hx
  obtain ⟨u,he⟩ := hu _ (layer_step hx)
  rw [pow_succ',mul_smul] at he
  have ht : x - (2^b : ℕ) • f u ∈ slice G b := by
    exact mem_slice.mpr ⟨(layer G b).sub_mem hx (mem_mult.mpr ⟨_,rfl⟩),
      by rw [smul_sub,he,sub_self]⟩
  obtain ⟨y,hy,z,hz⟩ := h _ ht
  obtain ⟨a,ha⟩ := hu _ (mem_slice.mp hy).1
  rw [pow_succ,mul_smul] at ha
  refine ⟨(2 : ℕ) • a + z + u,?_⟩
  rw [map_add,map_add,map_nsmul,smul_add,smul_add,ha,hz,sub_add_cancel]

theorem layers_onto [Finite G] (p : Primary G) (he : Ends (width G) d)
    (f : U →+ G) (hf : ∀ b < d, ∀ x ∈ slice G b,
      ∃ y ∈ slice G (b+1), ∃ z, y + (2^b : ℕ) • f z = x) :
    Function.Surjective f := by
  have ha : ∀ k b : ℕ, b+k=d → ontoLayer f b := by
    intro k
    induction k with
    | zero =>
      intro b hb x hx
      exact ⟨0,by rw [map_zero,smul_zero]; exact (p.layer_trivial (he b (by omega)) hx).symm⟩
    | succ k ih =>
      intro b hb
      exact down_one _ b (hf b (by omega)) (ih (b+1) (by omega))
  intro x
  obtain ⟨z,hz⟩ := ha d 0 (Nat.zero_add d) x (layer_zero x)
  exact ⟨z,by simpa using hz⟩

theorem Primary.reconstruct [Finite G] (p : Primary G) (he : Ends (width G) d) :
    Nonempty (Shape (width G) d ≃+ G) := by
  obtain ⟨f,hf⟩ := all_rows (G := G) d
  refine ⟨AddEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨layers_onto p he f hf,?_⟩)⟩
  rw [(shape_primary _ _).size,p.size,shape_width (fun _ _ hij => width_anti _ _ hij) he]

theorem Primary.iso_of_width [Finite G] [Finite U] (p : Primary G) (r : Primary U)
    (hw : width G = width U) : Nonempty (G ≃+ U) := by
  obtain ⟨d,hd⟩ := p.width_ends
  obtain ⟨f⟩ := p.reconstruct hd
  obtain ⟨g⟩ := r.reconstruct (show Ends (width U) d by rwa [← hw])
  have he : Nonempty (Shape (width G) d ≃+ Shape (width U) d) := by
    rw [hw]; exact ⟨AddEquiv.refl _⟩
  exact he.elim fun e => ⟨f.symm.trans (e.trans g)⟩

end Levels
