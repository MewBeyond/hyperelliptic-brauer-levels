import Levels.ResidualSample

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

theorem compare_both {α : Type} {f f' g g' : (α → Prop) → ℝ} {d u c : ℝ}
    (h₁ : ∀ P, |f P - f' P| ≤ d) (h₂ : ∀ P, |g P - g' P| ≤ u)
    (h₃ : ∀ P, |f' P - g' P| ≤ c) :
    |variation f g - variation f' g'| ≤ d + u := by
  have hx (P) : abs (|f P - g P| - |f' P - g' P|) ≤ d+u := by
    refine le_trans (b := |(f P - g P) - (f' P - g' P)|) ?_ ?_
    · have ht := abs_sub_abs_le_abs_sub (f' P - g' P) (f P - g P)
      rw [abs_sub_comm (f' P - g' P)] at ht
      exact abs_le.mpr ⟨by linarith,abs_sub_abs_le_abs_sub _ _⟩
    rw [show f P - g P - (f' P - g' P) = f P - f' P - (g P - g' P) by ring]
    exact (abs_sub _ _).trans (add_le_add (h₁ P) (h₂ P))
  have hf (P) : |f P - g P| ≤ c+(d+u) :=
    by linarith [(abs_le.mp (hx P)).2,h₃ P]
  have ha : variation f g ≤ variation f' g' + (d+u) :=
    variation_le fun P => by linarith [(abs_le.mp (hx P)).2,le_variation h₃ P]
  have hb : variation f' g' ≤ variation f g + (d+u) :=
    variation_le fun P => by linarith [(abs_le.mp (hx P)).1,le_variation hf P]
  rw [abs_le]
  constructor <;> linarith

variable {α : Type} {g e h b : ℕ} {S : Batch g} {δ : ℝ}
    (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ)
    (hh : 0 < h) (hp : 0 < S.deepProb h b)

include hg ha hs hh hp in
theorem compare_projected (f : Record → α) :
    |S.residualTV h b f - projectedTV e h b f| ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) + δ :=
  compare_both (renewal_transfer hg ha hs hh hp f) (ordinary_transfer hg ha hs f)
    (marginal_upper hs.parity hh f b)

end Levels.Batch
