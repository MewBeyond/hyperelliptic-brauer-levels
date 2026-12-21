import Levels.Transforms

noncomputable section

open Finset

namespace Levels

namespace Mass

variable {α β : Type} {μ : Mass α} {ν : Mass β} {f : α → ℕ} {g : β → ℕ}

theorem coeff_le {k : ℕ}
    (ht : ∀ z ∈ Set.Ioc (0:ℝ) 1, μ.score f k z = ν.score g k z) :
    μ.prob (fun i => f i = k) ≤ ν.prob (fun j => g j = k) := by
  let a := μ.prob (fun i => f i = k)
  let b := ν.prob (fun j => g j = k)
  by_contra! hn
  let z := (a-b)/2
  have hz : z ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨half_pos (sub_pos.mpr hn),by
      have ha : a ≤ 1 := μ.le_one _
      have hb : 0 ≤ b := ν.nn_prob _
      unfold z; linarith⟩
  have hc : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2⟩
  have hx : a ≤ b + z := by
    change a ≤ ν.prob (fun j => g j = k) + z
    apply le_trans (b := μ.score f k z)
    · rw [score_step _ _ k hc]
      exact le_add_of_nonneg_right (mul_nonneg hz.1.le (score_nn μ f (k+1) hc))
    · rw [ht _ hz, score_step _ _ k hc]
      exact add_le_add le_rfl (mul_le_of_le_one_right hz.1.le (score_le ν g _ hc))
  have hp : b < a := hn
  unfold z at hx
  linarith only [hp,hx]

theorem coefficients (hp : ∀ z ∈ Set.Ioc (0:ℝ) 1, μ.pgf f z = ν.pgf g z) (k : ℕ) :
    μ.prob (fun i => f i = k) = ν.prob (fun j => g j = k) := by
  have h : ∀ z ∈ Set.Ioc (0:ℝ) 1, μ.score f k z = ν.score g k z := by
    induction k with
    | zero => simpa only [score_zero] using hp
    | succ k ih =>
      have he := le_antisymm (coeff_le ih) (coeff_le fun z hz => (ih z hz).symm)
      intro z hz
      have hx := ih z hz
      have hc : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2⟩
      rw [score_step μ _ k hc,he,score_step ν _ k hc] at hx
      exact mul_left_cancel₀ hz.1.ne' (add_left_cancel hx)
  exact le_antisymm (coeff_le h) (coeff_le fun z hz => (h z hz).symm)

theorem pgf_law (hp : ∀ z ∈ Set.Ioc (0:ℝ) 1, μ.pgf f z = ν.pgf g z) (B : ℕ → Prop) :
    μ.prob (fun i => B (f i)) = ν.prob (fun j => B (g j)) := by
  rw [← (μ.sum_of_fibers f _).tsum_eq,← (ν.sum_of_fibers g _).tsum_eq]
  apply tsum_congr
  intro k
  by_cases hk : B k
  · refine Eq.trans ?_ ((coefficients hp k).trans ?_)
    · exact μ.congr fun _ _ => ⟨And.right,fun h => ⟨h.symm ▸ hk,h⟩⟩
    · exact ν.congr fun _ _ => ⟨fun h => ⟨h.symm ▸ hk,h⟩,And.right⟩
  · exact (μ.none (E := fun i => B (f i) ∧ f i = k) (fun _ _ h => hk (h.2 ▸ h.1))).trans
      (ν.none (E := fun i => B (g i) ∧ g i = k) (fun _ _ h => hk (h.2 ▸ h.1))).symm

end Mass

end Levels
