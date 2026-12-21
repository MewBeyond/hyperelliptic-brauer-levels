import Levels.Rigidity

noncomputable section

open Finset

namespace Levels

open scoped Classical

abbrev Rectangle (k b : ℕ) := Fin k → Cyc (b+1)

theorem rectangle_primary (k b : ℕ) : Primary (Rectangle k b) := by
  intro x
  refine ⟨b+1,?_⟩
  funext i
  have ht := addOrderOf_dvd_natCard (x i)
  rw [Nat.card_zmod] at ht
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ht

theorem rectangle_width (k b i : ℕ) :
    width (Rectangle k b) i = if i ≤ b then k else 0 := by
  unfold Rectangle
  rw [width_pi]
  by_cases h : i ≤ b <;> simp [width_cyclic,Nat.lt_succ_iff,h]

theorem rectangle_size (k b : ℕ) :
    Nat.card (Rectangle k b) = 2^(k*(b+1)) := by
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin,← pow_mul,mul_comm (b+1)]

theorem rectangle_log (k b : ℕ) :
    massLog (width (Rectangle k b)) = k*(b+1) := by
  rw [← (rectangle_primary _ _).log_size,rectangle_size,Nat.log_pow (by decide : 1 < 2)]

theorem floor_iff {G : Type} [AddCommGroup G] [Finite G] (p : Primary G)
    (k b : ℕ) : Nonempty (G ≃+ Rectangle k b) ↔
      k ≤ width G b ∧ Nat.log 2 (Nat.card G) - k*(b+1) = 0 := by
  rw [iso_criterion p (rectangle_primary _ _),p.log_size]
  constructor
  · intro hw
    rw [hw,rectangle_width,rectangle_log,if_pos le_rfl]
    simp
  · rintro ⟨hk,he⟩
    symm
    apply rigidity (rectangle_primary k b).width_ends p.width_ends
    · intro i
      rw [rectangle_width]
      split
      · exact hk.trans (width_anti _ _ (by assumption))
      · exact Nat.zero_le _
    · rw [rectangle_log]
      exact le_antisymm (width_floor p.width_ends (fun _ _ => width_anti _ _) hk)
        (Nat.le_of_sub_eq_zero he)

theorem minimum_shape {G : Type} [AddCommGroup G] {g : ℕ} {D : Marked G g}
    (hd : valid D) (hg : 2 ≤ g) (k b : ℕ) :
    Nonempty (G ≃+ Rectangle k b) ↔
      witnesses D k b ∧ Nat.log 2 (Nat.card G) - k*(b+1) = 0 := by
  letI := (hd 0).finite
  rw [witness_iff hd hg,floor_iff (hd 0).primary]

end Levels
