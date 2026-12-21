import Levels.PeriodShift

noncomputable section

open Finset

namespace Levels

/-- Infinite Selmer space with its Kummer quotient. -/
structure Kummer (G : Type) [AddCommGroup G] where
  S : Type
  [groupS : AddCommGroup S]
  π : S →+ G
  rank : ℕ

attribute [instance] Kummer.groupS

namespace Kummer

variable {G : Type} [AddCommGroup G]

/-- The divisible kernel and its first layer only. -/
structure Exact (K : Kummer G) : Prop where
  onto : Function.Surjective K.π
  div : ∀ (n : ℕ), 0 < n → ∀ x, K.π x = 0 → ∃ y, K.π y = 0 ∧ n • y = x
  basis : Nonempty ((Fin K.rank → Bit) ≃
      {x : K.S // K.π x = 0 ∧ (2 : ℕ) • x = 0})

variable {K : Kummer G}

def filtered (K : Kummer G) (b : ℕ) : AddSubgroup K.S :=
  (torsion K.S (2^(b+1))).map (nsmulAddMonoidHom (2^b))

theorem filtered_eq (K : Kummer G) (b : ℕ) : K.filtered b = slice K.S b := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine mem_slice.mpr ⟨mem_mult.mpr ⟨x,rfl⟩,?_⟩
    rw [nsmulAddMonoidHom_apply, ← mul_smul, ← pow_succ']
    exact hx
  · intro hz
    obtain ⟨⟨x,rfl⟩,hx⟩ := mem_slice.mp hz
    exact ⟨x,show (2^(b+1) : ℕ) • x = 0 by rw [pow_succ', mul_smul]; exact hx,rfl⟩

theorem slice_image (K : Kummer G) {b : ℕ} {x : K.S} (hx : x ∈ slice K.S b) :
    K.π x ∈ slice G b := by
  obtain ⟨⟨y,rfl⟩,hy⟩ := mem_slice.mp hx
  exact mem_slice.mpr ⟨mem_mult.mpr ⟨K.π y,(map_nsmul _ _ _).symm⟩,
    by rw [← map_nsmul,hy,map_zero]⟩

theorem Exact.lift (h : K.Exact) {b : ℕ} {x : G} (hx : x ∈ slice G b) :
    ∃ z ∈ slice K.S b, K.π z = x := by
  obtain ⟨⟨y,rfl⟩,hy⟩ := mem_slice.mp hx
  obtain ⟨z,rfl⟩ := h.onto y
  have hn : K.π ((2^(b+1) : ℕ) • z) = 0 := by
    rw [map_nsmul,pow_succ',mul_smul]; exact hy
  obtain ⟨t,ht,he⟩ := h.div (2^(b+1)) (by positivity) _ hn
  refine ⟨(2^b : ℕ) • (z-t),mem_slice.mpr ⟨mem_mult.mpr ⟨_,rfl⟩,?_⟩,?_⟩
  · rw [← mul_smul,← pow_succ',smul_sub,he,sub_self]
  · rw [map_nsmul,map_sub,ht,sub_zero,nsmulAddMonoidHom_apply]

theorem Exact.in_layer (h : K.Exact) (b : ℕ)
    (x : {u : K.S // K.π u = 0 ∧ (2 : ℕ) • u = 0}) : x.val ∈ slice K.S b := by
  obtain ⟨y,_,hy⟩ := h.div (2^b) (by positivity) _ x.property.1
  exact mem_slice.mpr ⟨mem_mult.mpr ⟨y,hy⟩,x.property.2⟩

end Kummer

end Levels
