import Levels.RootAction
import Levels.TwoRows
import Levels.Weil

noncomputable section

open Finset

namespace Levels.Roots

variable {g : ℕ} {B : Forms (Point g)}

def changeForm (σ : Equiv.Perm (Letter g)) (B : Forms (Point g)) :
    Forms (Point g) := LinearMap.mk₂ Bit
      (fun x y => B (move σ x) (move σ y) + B x y)
      (by intros; simp; abel)
      (by intros; simp [mul_add])
      (by intros; simp; abel)
      (by intros; simp [mul_add])

theorem change_usage (hb : Alt B) (i j : Letter g) (x y : Point g) :
    changeForm (Equiv.swap i j) B x y =
      gap i j x * B (atom i + atom j) y + B (atom i + atom j) x * gap i j y := by
  change B (move _ x) (move _ y) + B x y = _
  rw [swap_expand, swap_expand]
  generalize atom i + atom j = z
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hb z, mul_zero, add_zero]
  rw [hb.flip x z, mul_comm (gap i j y)]
  rw [add_comm _ (B x y), ← add_assoc, ← add_assoc, bitPair, zero_add]

theorem swap_rank (hb : Alt B) (i j : Letter g) :
    Module.finrank Bit (LinearMap.range (changeForm (Equiv.swap i j) B)) ≤ 2 :=
  two_rows _ (gap i j) (B (atom i + atom j)) (change_usage hb i j)

def InvariantCoset (B : Forms (Point g)) : Prop :=
  ∀ σ, ∃ c : Bit, changeForm σ B = c • weil g

theorem swap_fix (hg : 2 ≤ g) (hb : Alt B) (h : InvariantCoset B)
    (i j : Letter g) (x y : Point g) :
    B (move (Equiv.swap i j) x) (move (Equiv.swap i j) y) = B x y := by
  obtain ⟨c, hc⟩ := h (Equiv.swap i j)
  have h0 : c = 0 := by
    by_contra hn
    have hone : c = 1 := (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) c hn
    have ha := swap_rank hb i j
    rw [hc, hone, one_smul, rank_weil] at ha
    omega
  apply bitSame
  change changeForm (Equiv.swap i j) B x y = 0
  rw [hc, h0, zero_smul]
  rfl

end Levels.Roots
