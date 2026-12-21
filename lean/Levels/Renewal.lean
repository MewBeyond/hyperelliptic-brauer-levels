import Levels.FlatEvent

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem negative_side (b : ℕ) (B : Record → Prop) :
    ordinary e B - renewal e h b B ≤ renewalError e h b := by
  refine (sub_le_sub_left (share_le he hh b B) _).trans ?_
  rw [← graph_gap he hh,graph_equal he hh]
  let f := fun (U : Record → Prop) v => pay (U (original e v)) ((pre e).w v)
  let g := fun (U : Record → Prop) v =>
    flatWeight e h b * pay (U (original e v)) ((post e h).w v)
  have hf (U) : Summable (f U) := (pre e).summable _
  have hg (U) : Summable (g U) := ((post e h).summable _).mul_left _
  have hs (U) : ordinary e U - share e h b U = ∑' v, (f U v - g U v) := by
    rw [(hf U).tsum_sub (hg U)]
    simp only [ordinary,share,Mass.prob,f,g,tsum_mul_left]
  rw [hs,hs]
  apply ((hf B).sub (hg B)).tsum_le_tsum _ ((hf onGraph).sub (hg onGraph))
  intro v
  simp only [f,g,graph_test]
  by_cases hv : v = []
  · subst v
    by_cases hz : B (original e [])
    · simpa [hz] using (sub_nonpos.mpr (flat_empty he hh b))
    · simp [hz]
  · by_cases hz : B (original e v)
    · simp [hz,hv]
    · simpa [hz,hv] using (sub_nonneg.mpr (flat_nonempty he hh b hv))

theorem renewal_bound (b : ℕ) (B : Record → Prop) :
    |renewal e h b B - ordinary e B| ≤ renewalError e h b := by
  have heq : ordinary e B + ordinary e (fun z => ¬ B z) = 1 :=
    (pre e).total_split _
  rw [abs_le]
  constructor
  · linarith [negative_side he hh b B]
  · linarith [renewal_complement he hh b B,negative_side he hh b (fun z => ¬ B z)]

theorem renewal_exact (b : ℕ) : renewalTV e h b = renewalError e h b := by
  apply le_antisymm (variation_le (renewal_bound he hh b))
  have ht := le_variation (renewal_bound he hh b) onGraph
  rw [abs_sub_comm,graph_gap he hh] at ht
  exact (le_abs_self _).trans ht

theorem renewal_expansion (b : ℕ) :
    |renewalTV e h b - leadingWide e * Q^h| ≤ 2 * (Q^h)^2 := by
  rw [renewal_exact he hh]
  exact renewal_rate he hh b

end Levels.Path
