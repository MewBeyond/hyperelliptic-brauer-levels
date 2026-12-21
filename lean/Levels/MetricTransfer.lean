import Levels.Rare

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

theorem compare_tv {α : Type} {f g h : (α → Prop) → ℝ} {δ C : ℝ}
    (he : ∀ P, |f P - g P| ≤ δ) (hu : ∀ P, |g P - h P| ≤ C) :
    |variation f h - variation g h| ≤ δ := by
  have hx (P) : |f P - h P| ≤ δ+C :=
    (abs_sub_le _ (g P) _).trans (add_le_add (he P) (hu P))
  have hf : variation f h ≤ δ + variation g h :=
    variation_le fun P => (abs_sub_le _ (g P) _).trans
      (add_le_add (he P) (le_variation hu P))
  have hg : variation g h ≤ δ + variation f h :=
    variation_le fun P => (abs_sub_le _ (f P) _).trans
      (add_le_add (by rw [abs_sub_comm]; exact he P) (le_variation hx P))
  apply abs_le.mpr
  constructor <;> linarith

variable {g e : ℕ} {S : Batch g} {δ : ℝ}
    (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ) {h : ℕ} (hh : 0 < h)
include hg ha hs hh

theorem difference {b : ℕ} (hp : 0 < S.deepProb h b) :
    |S.condTV e h b - tv e h b| ≤ 2*δ/(entrance (e+2*h)*q (e+2*h)^b) :=
  compare_tv (conditional_transfer hg ha hs hh hp) (distance_bound hs.parity hh b)

theorem relative_difference {b : ℕ} (hp : 0 < S.deepProb h b) :
    |S.condTV e h b / t (e+2*h)^b - tv e h b / t (e+2*h)^b| ≤
      2/entrance (e+2*h) * (δ/q (e+2*h+2)^b) := by
  rw [← sub_div,abs_div,abs_of_pos (pow_pos (tpos _) _)]
  refine (div_le_div_of_nonneg_right (difference hg ha hs hh hp)
    (pow_pos (tpos _) _).le).trans_eq ?_
  rw [rate]
  simp only [div_eq_mul_inv,mul_inv]
  ring

omit hh in
theorem relative_probability (b : ℕ) :
    |(mainC (e+2*h)*q (e+2*h)^b - S.deepProb h b) / q (e+2*h+2)^b -
      discrepancy e h b / q (e+2*h+2)^b| ≤ δ/q (e+2*h+2)^b := by
  rw [discrepancy,← sub_div,sub_sub_sub_cancel_left,abs_div,
    abs_of_pos (pow_pos (qpos _) _),abs_sub_comm]
  exact div_le_div_of_nonneg_right (deep_transfer hg ha hs h b) (pow_pos (qpos _) _).le

end Levels.Batch
