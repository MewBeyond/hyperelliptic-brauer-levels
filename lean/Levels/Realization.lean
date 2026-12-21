import Levels.Reciprocity

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {g : ℕ} {D : Site G g} {x : G}

theorem ConstantMaps.Exact.lift {L : ConstantMaps D} (h : L.Exact) (hd : D.Picard x)
    (hm : D.Comparison x) (P : D.Adele) {n : ℕ} {u : G} (hu : n • u = 0) :
    ∃ y ∈ D.bracket n, y ∈ D.LC ∧ ∀ p, D.eval p y = D.ct x u := by
  obtain ⟨z,hz⟩ := h.edge_onto (D.includeH (D.includeG u))
  have hl : z.val ∈ D.LC := by
    apply h.localKer
    intro v
    rw [hz,← hd.naturality,h.restriction,map_zero]
  have hn : n • D.edge z = 0 := by
    rw [hz,← map_nsmul,← map_nsmul,hu,map_zero,map_zero]
  obtain ⟨y,hy,hl',he⟩ := h.subtract hl hn P
  rcases hm z u hl hz.symm P with ha|ha
  · exact ⟨y,hy,hl',fun p => (he p).trans ha⟩
  · exact ⟨-y,(D.bracket _).neg_mem hy,D.LC.neg_mem hl',fun p =>
      by rw [map_neg,he,ha,neg_neg]⟩

/-- An alternative list of inputs that only uses finiteness and ordinary
comparison theorems. It does not require prescribed-level realization. -/
structure Site.Foundations (D : Site G g) (x : G) : Prop where
  primary : Primary G
  finite : Finite G
  points : Nonempty D.Adele
  geometric : D.geometry.Exact
  pic : D.Picard x
  alt : Alternating D.ct
  dual : Separates D.ct
  manin : D.Comparison x
  subgroup : D.Creutz
  constants : ∃ L : ConstantMaps D, L.Exact

theorem Site.Foundations.realizes (h : D.Foundations x) : D.Realizes x := by
  letI := h.finite
  intro b
  obtain ⟨y,hy,hv⟩ := (decompose h.primary h.alt h.dual).prescribe x b
  obtain ⟨L,hL⟩ := h.constants
  obtain ⟨P⟩ := h.points
  rw [← hv]
  exact hL.lift h.pic h.manin P hy

theorem Site.Foundations.inputs (h : D.Foundations x) : D.Inputs x :=
  ⟨h.primary,h.finite,h.points,h.geometric,h.pic,h.alt,h.manin,h.subgroup,h.realizes⟩

theorem Site.Foundations.full (h : D.Foundations x) (hg : 2 ≤ g) (b : ℕ) :
    (D.Survives b ↔ x ∈ layer G b) ∧
    ∀ P : D.Adele, Set.range (fun z : ↥(D.bracket (2^b) ⊓ D.LC) => D.eval P z.val) =
      {v | ∃ j < trajectory x b, j • unitValue (trajectory x b) = v} :=
  ⟨Site.full_test h.inputs hg b,Site.image_exact h.inputs hg b⟩

structure Twist.Base (A : Twist g) : Prop where
  geometry : ∀ x, (A.D x).Foundations x
  kummer : A.K.Exact

theorem Twist.Base.good {A : Twist g} (h : A.Base) : A.Good :=
  ⟨fun x => (h.geometry x).inputs,(h.geometry 0).dual,h.kummer⟩

end Levels
