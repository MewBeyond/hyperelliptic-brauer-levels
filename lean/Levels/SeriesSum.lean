import Levels.BoxSum

noncomputable section

open Finset

namespace Levels.Digits

open Mat Filter Topology

theorem weight_nn {u : ℝ} (hu : Admissible u) (a : Space) : 0 ≤ weight u a :=
  factor_nn hu.1 _ _

theorem exhaustion (u : ℝ) (a : Space) :
    Tendsto (fun d => pay (Ends a.val d) (weight u a)) atTop (𝓝 (weight u a)) := by
  obtain ⟨d,hd⟩ := a.property
  refine tendsto_const_nhds.congr' ?_
  exact (eventually_ge_atTop d).mono fun _ hk =>
    (pay_yes (fun i hi => hd i (hk.trans hi) : Ends a.val _) _).symm

theorem bounded {u : ℝ} (hu : Admissible u) (S : Finset Space) :
    ∑ a ∈ S, weight u a ≤ (aInf u)⁻¹ := by
  apply le_of_tendsto_of_tendsto (tendsto_finset_sum
    (f := fun a d => pay (Ends a.val d) (weight u a)) S (fun a _ => exhaustion u a))
    ((Alimit hu).inv₀ (aInf_pos hu).ne')
  apply Eventually.of_forall
  intro d
  exact (Summable.sum_le_tsum S (fun i _ => pay_nonneg _ (weight_nn hu i))
    (controlled hu d).summable).trans_eq (controlled hu d).tsum_eq

theorem infinite {u : ℝ} (hu : Admissible u) :
    HasSum (weight u) (aInf u)⁻¹ := by
  have hs : Summable (weight u) := summable_of_sum_le (weight_nn hu) (bounded hu)
  have he : ∑' a, weight u a = (aInf u)⁻¹ := by
    refine le_antisymm (hs.tsum_le_of_sum_le (bounded hu)) ?_
    apply le_of_tendsto' ((Alimit hu).inv₀ (aInf_pos hu).ne')
    intro d
    have h := controlled hu d
    rw [← h.tsum_eq]
    exact h.summable.tsum_le_tsum (fun i => pay_le _ (weight_nn hu i)) hs
  rw [← he]
  exact hs.hasSum

def series (s : ℕ) : Mass Space where
  w a := aInf (t s) * weight (t s) a
  nn a := mul_nonneg (aInf_pos (tvalid _)).le (weight_nn (tvalid _) a)
  total := by
    have ht := (infinite (tvalid s)).mul_left (aInf (t s))
    rwa [mul_inv_cancel₀ (aInf_pos (tvalid s)).ne'] at ht

def segment (s d : ℕ) : Mass (Box d) where
  w a := A (t s) d * factor (t s) a.val d
  nn a := mul_nonneg (Apos (tvalid _).lt _).le (factor_nn (tpos _).le _ _)
  total := by
    have ht := (box_sum (tvalid s) d).mul_left (A (t s) d)
    rwa [mul_inv_cancel₀ (Apos (tvalid s).lt d).ne'] at ht

end Levels.Digits
