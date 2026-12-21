import Levels.DualValues

noncomputable section

open Finset

namespace Levels

open scoped Classical

/-- The direct sum of local Brauer groups is U. The map slot puts an
invariant at one finite place. No surjectivity at a real place is needed. -/
structure Constants where
  C : Type
  [constantGroup : AddCommGroup C]
  U : Type
  [localGroups : AddCommGroup U]
  loc : C →+ U
  total : U →+ Values
  slot : Values →+ U

attribute [instance] Constants.constantGroup Constants.localGroups

namespace Constants

structure Reciprocity (L : Constants) : Prop where
  diagonal : Function.Injective L.loc
  sum : ∀ c, L.total (L.loc c) = 0
  exactness : ∀ u, L.total u = 0 → ∃ c, L.loc c = u
  place : ∀ a, L.total (L.slot a) = a

theorem Reciprocity.root {L : Constants} (h : L.Reciprocity) {n : ℕ} {c : L.C}
    {u : L.U} (hu : n • u = L.loc c) : ∃ a : L.C, n • a = c := by
  have hn : n • L.total u = 0 := by rw [← map_nsmul,hu,h.sum]
  obtain ⟨a,ha⟩ := h.exactness (u-L.slot (L.total u)) (by rw [map_sub,h.place,sub_self])
  refine ⟨a,h.diagonal ?_⟩
  rw [map_nsmul,ha,smul_sub,← map_nsmul,hn,map_zero,sub_zero,hu]

end Constants

variable {G : Type} [AddCommGroup G] {g : ℕ}

/-- The global and local constant maps and evaluation at an adelic point. -/
structure ConstantMaps (D : Site G g) extends Constants where
  pull : C →+ D.B
  localValue : D.Adele → D.B →+ U

namespace ConstantMaps

variable {D : Site G g}

/-- Remaining exactness and naturality inputs for the reverse direction. -/
structure Exact (L : ConstantMaps D) : Prop where
  reciprocity : L.toConstants.Reciprocity
  edge_onto : Function.Surjective D.edge
  ker : ∀ z : D.restrict.ker, D.edge z = 0 → ∃ a, L.pull a = z.val
  pulls : ∀ c, L.pull c ∈ D.LC
  natural : ∀ p c, L.localValue p (L.pull c) = L.loc c
  evaluation : ∀ p z, L.total (L.localValue p z) = D.eval p z
  independent : ∀ p q z, z ∈ D.LC → D.eval p z = D.eval q z
  restriction : ∀ v x, D.resH v (D.includeG x) = 0
  localKer : ∀ z : D.restrict.ker, (∀ v, D.resY v (D.edge z) = 0) → z.val ∈ D.LC

variable {L : ConstantMaps D} (h : L.Exact)
include h

theorem Exact.subtract {n : ℕ} {z : D.restrict.ker} (hl : z.val ∈ D.LC)
    (hz : n • D.edge z = 0) (P : D.Adele) :
    ∃ y ∈ D.bracket n, y ∈ D.LC ∧ ∀ p, D.eval p y = D.eval P z.val := by
  obtain ⟨c,hc⟩ := h.ker (n • z) (by rw [map_nsmul,hz])
  change L.pull c = n • z.val at hc
  have hm : n • L.localValue P z.val = L.loc c := by rw [← map_nsmul,← hc,h.natural]
  obtain ⟨a,ha⟩ := h.reciprocity.root hm
  refine ⟨z.val - L.pull a,D.mem_bracket.mpr ?_,D.LC.sub_mem hl (h.pulls _),fun p => ?_⟩
  · rw [smul_sub,← map_nsmul,ha,hc,sub_self]
  · rw [map_sub,h.independent p P _ hl,← h.evaluation p,h.natural,h.reciprocity.sum,sub_zero]

end ConstantMaps

end Levels
