import Levels.Invariant

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ}

theorem gap_zero {x : Point g} (hh : ∀ i j, x.val i = x.val j) : x = 0 := by
  have h : x.val 0 = 0 := by
    rw [← oddMany (x.val 0) g, ← zeroSum x]
    exact sum_congr rfl (fun i _ => hh 0 i)
  ext i
  exact (hh i 0).trans h

theorem no_invariants {x : Point g} (hh : ∀ σ, move σ x = x) : x = 0 := by
  apply gap_zero
  intro i j
  have ht := congrArg (fun z : Point g => z.val j) (hh (Equiv.swap i j))
  simpa using ht

def Stable (U : Submodule Bit (Point g)) : Prop :=
  ∀ (σ : Equiv.Perm (Letter g)) (x : Point g), x ∈ U → move σ x ∈ U

theorem pair_in (U : Submodule Bit (Point g)) (hU : Stable U)
    (hne : U ≠ ⊥) : ∀ i j : Letter g, atom i + atom j ∈ U := by
  have ht : ∃ x ∈ U, x ≠ (0 : Point g) := by
    by_contra! he
    exact hne (eq_bot_iff.mpr (fun x hx => he x hx))
  obtain ⟨x,hx,hn⟩ := ht
  have hd : ∃ i j, x.val i ≠ x.val j := by
    by_contra! he
    exact hn (gap_zero he)
  obtain ⟨a,b,hab⟩ := hd
  have ha : a ≠ b := fun e => hab (congrArg x.val e)
  have hg : gap a b x = 1 := by
    apply (show ∀ z : Bit, z ≠ 0 → z = 1 by decide)
    exact fun he => hab (bitSame he)
  have hv := U.add_mem hx (hU (Equiv.swap a b) x hx)
  rw [swap_expand,hg,one_smul,← add_assoc,binaryModulePair,zero_add] at hv
  have hrow (j : Letter g) : atom a + atom j ∈ U := by
    by_cases hj : a = j
    · subst j; simp
    have hp := hU (Equiv.swap b j) _ hv
    rwa [map_add,move_atom,move_atom,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ha hj] at hp
  intro i j
  have hp := U.add_mem (hrow i) (hrow j)
  rwa [add_add_add_comm, binaryModulePair,zero_add] at hp

theorem irreducible (U : Submodule Bit (Point g)) (hU : Stable U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  apply top_unique
  intro x _
  have h : ∑ i, x.val i • (atom i + atom 0) ∈ U :=
    U.sum_mem fun i _ => U.smul_mem _ (pair_in U hU hu i 0)
  rwa [show (∑ i, x.val i • (atom i + atom 0)) =
      (∑ i, x.val i • atom i) + ∑ i, x.val i • atom 0 by simp [smul_add,sum_add_distrib],
    expand, ← sum_smul,zeroSum,zero_smul,add_zero] at h

end Levels.Roots
