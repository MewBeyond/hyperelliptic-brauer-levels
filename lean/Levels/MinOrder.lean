import Levels.Rectangle
import Levels.Rates

noncomputable section

open Finset

namespace Levels

open scoped Classical

open Path Mat Filter Topology

theorem first_at {G : Type} [AddCommGroup G] {g : ℕ} {D : Marked G g}
    (hd : valid D) (hg : 2 ≤ g) {k b : ℕ} (hk : 0 < k)
    (hr : Nonempty (G ≃+ Rectangle k b)) :
    ∃ x : G, addOrderOf x = 2 ∧ ∀ i, (D x).Survives i ↔ i ≤ b := by
  letI := (hd 0).finite
  obtain ⟨f⟩ := hr
  have he : width G (b+1) = 0 := by rw [width_iso f,rectangle_width,if_neg (by omega)]
  have hp : 0 < survivors D 1 b := by
    rw [table_exact hd hg _ _ (by decide),table_pos (by decide),
      width_iso f,rectangle_width,if_pos (by omega)]
    exact hk
  obtain ⟨x,hx,ht⟩ := number_pos.mp hp
  have hn : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨x,hx,fun i => ?_⟩
  rw [Site.full_test (hd _) hg]
  have h₁ := (Site.full_test (hd _) hg b).mp ht
  exact ⟨fun hi => by
    by_contra! hb
    exact hn ((hd 0).primary.layer_trivial he (layer_anti hb hi)),fun hi => layer_anti hi h₁⟩

namespace Batch

variable {g : ℕ} (S : Batch g)

def shapeProb (h b : ℕ) :=
  frequency (fun i => Nonempty ((S.twist i).G ≃+ Rectangle (2*h) b))

theorem shape_prob (hg : 2 ≤ g) (ha : S.Arithmetic) (h b : ℕ) :
    S.shapeProb h b = S.jointProb h b (fun j => j = 0) :=
  frequency_same fun i => minimum_shape (ha i).marked hg _ _

variable {S} {e h : ℕ} {δ : ℝ}
    (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ) (hh : 0 < h)
include hg ha hs hh
theorem shape_error (b : ℕ) :
    |S.shapeProb h b - entrance (e+2*h) * q (e+2*h)^b * law (e+2*h) e| ≤ δ := by
  have ht := low_order hg ha hs hh (b := b) (B := fun j => j = 0) (by intro i hi; omega)
  have hu : law (e+2*h) e = A (t e) h :=
    (congrFun (after_eq hs.parity h) []).trans (cond_nil _ _)
  rw [zero_atom] at ht
  rw [shape_prob S hg ha,entrance_split,hu]
  convert ht using 2
  ring

theorem shape_exists {b : ℕ}
    (hu : δ < entrance (e+2*h) * q (e+2*h)^b * law (e+2*h) e) :
    ∃ i : S.I, Nonempty ((S.twist i).G ≃+ Rectangle (2*h) b) := by
  haveI := hs.finite
  haveI := hs.populated
  apply frequency_pos.mp
  change 0 < S.shapeProb h b
  linarith only [hu,(abs_le.mp (shape_error hg ha hs hh b)).1]

end Batch

end Levels
