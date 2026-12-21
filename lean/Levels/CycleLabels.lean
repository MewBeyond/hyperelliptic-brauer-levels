import Levels.Automorphism
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section

open Finset

namespace Levels.Roots

open Equiv Equiv.Perm

variable {g : ℕ} (σ : Perm (Letter g))

abbrev Label := ↥(Function.fixedPoints σ) ⊕ ↥(σ.cycleFactorsFinset)

def label (i : Letter g) : Label σ :=
  if hi : σ i = i then Sum.inl ⟨i,hi⟩
  else Sum.inr ⟨σ.cycleOf i,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hi)⟩

theorem label_onto : Function.Surjective (label σ) := by
  rintro (⟨i,hi⟩ | ⟨τ,hτ⟩)
  · exact ⟨i,dif_pos hi⟩
  · obtain ⟨i,hi,_⟩ := (mem_cycleFactorsFinset_iff.mp hτ).1
    have h1 : τ i = σ i := (mem_cycleFactorsFinset_iff.mp hτ).2 i (mem_support.mpr hi)
    have he : σ i ≠ i := fun hx => hi (h1.trans hx)
    refine ⟨i,?_⟩
    rw [label,dif_neg he]
    exact congrArg Sum.inr (Subtype.ext (cycle_is_cycleOf (mem_support.mpr hi) hτ).symm)

theorem label_apply (i : Letter g) : label σ (σ i) = label σ i := by
  by_cases hi : σ i = i
  · rw [hi]
  rw [label,label,dif_neg (show σ (σ i) ≠ σ i from fun hc => hi (σ.injective hc)),dif_neg hi]
  exact congrArg Sum.inr (Subtype.ext (cycleOf_self_apply σ i))

theorem fibers {i j : Letter g} (h : label σ i = label σ j) : σ.SameCycle i j := by
  unfold label at h
  split at h <;> split at h
  · obtain rfl : i = j := congrArg Subtype.val (Sum.inl.inj h)
    exact SameCycle.refl _ _
  · contradiction
  · contradiction
  next hi hj => exact (sameCycle_iff_cycleOf_eq_of_mem_support
    (mem_support.mpr hi) (mem_support.mpr hj)).mpr (congrArg Subtype.val (Sum.inr.inj h))

abbrev FixedFull := {v : Vect (Letter g) // ∀ i, v (σ i) = v i}

theorem fixed_card : Nat.card (FixedFull σ) = 2 ^ Fintype.card (Label σ) := by
  let f : (Label σ → Bit) → FixedFull σ :=
    fun a => ⟨a ∘ label σ, fun i => congrArg a (label_apply σ i)⟩
  have hin : Function.Injective f := by
    intro a b hab
    funext i
    obtain ⟨j,rfl⟩ := label_onto σ i
    exact congrFun (congrArg Subtype.val hab) j
  have hs : Function.Surjective f := by
    intro v
    choose rep hrep using label_onto σ
    refine ⟨v.val ∘ rep, Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨k,hk⟩ := (fibers σ (hrep (label σ i))).exists_nat_pow_eq
    change v.val (rep (label σ i)) = v.val i
    generalize rep (label σ i) = j at hk ⊢
    rw [← hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Perm.mul_apply,v.property]; exact ih
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hin,hs⟩),Nat.card_fun,Nat.card_zmod,
      Nat.card_eq_fintype_card]

end Levels.Roots
