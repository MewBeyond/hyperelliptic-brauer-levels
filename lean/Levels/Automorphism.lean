import Levels.Universal

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ}

theorem pair_fixed (f : Point g ≃ₗ[Bit] Point g)
    (h : ∀ σ x, f (move σ x) = move σ (f x)) (i j : Letter g) :
    f (atom i + atom j) = atom i + atom j := by
  have he : atom i + atom j = atom i + move (Equiv.swap i j) (atom i) := by
    rw [move_atom,Equiv.swap_apply_left]
  have hz : f (atom i + atom j) = gap i j (f (atom i)) • (atom i + atom j) := by
    calc
      _ = f (atom i) + move (Equiv.swap i j) (f (atom i)) := by rw [he,map_add,h]
      _ = _ := by rw [swap_expand,← add_assoc,binaryModulePair,zero_add]
  by_cases h0 : gap i j (f (atom i)) = 0
  · rw [h0,zero_smul] at hz
    exact hz.trans ((map_eq_zero_iff f f.injective).mp hz).symm
  · have h1 := (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) _ h0
    rwa [h1,one_smul] at hz

theorem equivariant_trivial (f : Point g ≃ₗ[Bit] Point g)
    (h : ∀ σ x, f (move σ x) = move σ (f x)) : ∀ x, f x = x := by
  intro x
  have he : (∑ i, x.val i • (atom i + atom 0)) = x := by
    simp only [smul_add,sum_add_distrib,expand,← sum_smul,zeroSum,zero_smul,add_zero]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,pair_fixed f h]
  exact he

/-- All twists pass the Tamagawa comparison once both endpoint quotients
have the first layer of the original module. -/
theorem favored {ι : Type} (S : Finset ι)
    (sizes : Submodule Bit (Point g) → ι → ℕ)
    (same : ∀ i, sizes ⊤ i = sizes ⊥ i)
    (U : Submodule Bit (Point g)) (hs : Stable U) :
    ∏ i ∈ S, sizes U i = ∏ i ∈ S, sizes ⊥ i := by
  rcases irreducible U hs with rfl | rfl
  · rfl
  · exact prod_congr rfl (fun i _ => same i)

end Levels.Roots
