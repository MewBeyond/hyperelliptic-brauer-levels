import Levels.Symmetry

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ}

/-- Section argument at an arbitrary letter. The second summand of the
permutation module removes the constant part of the cobounding vector. -/
theorem universal_zero {Γ : Type} [Group Γ]
    (π : Γ →* Equiv.Perm (Letter g)) (hs : Function.Surjective π)
    (f : Γ → Point g)
    (h : ∀ a b, f (a*b) = f a + move (π a) (f b))
    (hl : ∀ a, ∃ x, f a = x + move (π a) x) :
    ∃ y, ∀ a, f a = y + move (π a) y := by
  classical
  have trans (j : Letter g) : ∃ a, π a 0 = j := by
    obtain ⟨a,ha⟩ := hs (Equiv.swap 0 j)
    exact ⟨a,by rw [ha,Equiv.swap_apply_left]⟩
  choose u hu using trans
  let v : Vect (Letter g) := fun i => (f (u i)).val i
  have fixed (a : Γ) (ha : π a 0 = 0) : (f a).val 0 = 0 := by
    obtain ⟨x,hx⟩ := hl a
    have hv := (π a).symm_apply_eq.mpr ha.symm
    rw [hx]
    change x.val 0 + (move (π a) x).val 0 = 0
    rw [move_apply,hv,bitPair]
  refine ⟨proj g v, fun a => ?_⟩
  ext i
  let j := (π a).symm i
  let z := (u i)⁻¹ * (a * u j)
  have hz : π z 0 = 0 := by
    simp only [z,map_mul,map_inv,Equiv.Perm.mul_apply,hu]
    exact (π (u i)).symm_apply_eq.mpr (by rw [hu]; exact (π a).apply_symm_apply i)
  have hy : f a + move (π a) (f (u j)) = f (u i) + move (π (u i)) (f z) := by
    rw [← h,← h]
    simp [z]
  have hc := congrArg (fun x : Point g => x.val i) hy
  have ht : (π (u i)).symm i = 0 := (π (u i)).symm_apply_eq.mpr (hu i).symm
  change (f a).val i + v j = v i + (move _ (f z)).val i at hc
  rw [move_apply,ht,fixed _ hz,add_zero] at hc
  change (f a).val i = v i + total g v + (v j + total g v)
  rw [add_add_add_comm,bitPair,add_zero,← hc,add_assoc,bitPair,add_zero]

end Levels.Roots
