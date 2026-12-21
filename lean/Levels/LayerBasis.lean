import Levels.CyclicLifts

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G]

def descend (G : Type) [AddCommGroup G] (b : ℕ) :
    ↥(slice G (b+1)) →ₗ[Bit] ↥(slice G b) :=
  (AddSubgroup.inclusion (show slice G (b+1) ≤ slice G b from
    fun _ hx => mem_slice.mpr
      ⟨layer_anti (Nat.le_succ b) (mem_slice.mp hx).1,(mem_slice.mp hx).2⟩)).toZModLinearMap 2

theorem descend_inj (b : ℕ) : Function.Injective (descend G b) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : ↥(slice G b) => u.val) h)

abbrev Row (G : Type) [AddCommGroup G] (b : ℕ) :=
  Fin (width G b - width G (b+1)) → Cyc (b+1)

theorem layer_basis (G : Type) [AddCommGroup G] [Finite G] (b : ℕ) :
    ∃ f : Row G b →+ G, ∀ x ∈ slice G b,
      ∃ y ∈ slice G (b+1), ∃ z, y + (2^b : ℕ) • f z = x := by
  let V := LinearMap.range (descend G b)
  obtain ⟨U,hU⟩ := V.exists_isCompl
  have hv : Module.finrank Bit V = width G (b+1) :=
    LinearMap.finrank_range_of_inj (descend_inj b)
  have hu : Module.finrank Bit U = width G b - width G (b+1) := by
    have ht : Module.finrank Bit V + Module.finrank Bit U = width G b :=
      Submodule.finrank_add_eq_of_isCompl hU
    omega
  obtain ⟨f,hf⟩ := lift_basis U.subtype.toAddMonoidHom
    (Module.finBasisOfFinrankEq Bit U hu)
  refine ⟨f,fun x hx => ?_⟩
  have ht : (⟨x,hx⟩ : ↥(slice G b)) ∈ V ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨_,⟨y,rfl⟩,w,hw,he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨z,hz⟩ := hf ⟨w,hw⟩
  exact ⟨y.val,y.property,z,by rw [hz]; exact congrArg (fun u : ↥(slice G b) => u.val) he⟩

theorem all_rows [Finite G] (d : ℕ) :
    ∃ f : Shape (width G) d →+ G, ∀ b < d, ∀ x ∈ slice G b,
      ∃ y ∈ slice G (b+1), ∃ z, y + (2^b : ℕ) • f z = x := by
  choose r hr using layer_basis G
  let f := fun i : Fin d => r i.val
  refine ⟨assemble (V := fun i : Fin d => Row G i.val) f,?_⟩
  intro b hb x hx
  obtain ⟨y,hy,z,he⟩ := hr b x hx
  let i : Fin d := ⟨b,hb⟩
  refine ⟨y,hy,Pi.single i z,?_⟩
  rw [assemble_single]
  exact he

end Levels
