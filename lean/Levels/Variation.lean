import Levels.Dominance

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- Event convention, so there is no factor of two for signed masses. -/
def variation {α : Type} (μ ν : (α → Prop) → ℝ) :=
    sSup (Set.range fun P => |μ P - ν P|)

theorem variation_le {α : Type} {μ ν : (α → Prop) → ℝ} {a : ℝ}
    (h : ∀ P, |μ P - ν P| ≤ a) : variation μ ν ≤ a := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨P,rfl⟩
  exact h P

theorem le_variation {α : Type} {μ ν : (α → Prop) → ℝ} {a : ℝ}
    (h : ∀ P, |μ P - ν P| ≤ a) (P : α → Prop) : |μ P - ν P| ≤ variation μ ν := by
  apply le_csSup _ (Set.mem_range_self P)
  refine ⟨a,?_⟩
  rintro _ ⟨B,rfl⟩
  exact h B

theorem compare_complement {M F N V : ℝ} (hf : 0 < F) (hv : 0 < V) (hs : F ≤ V)
    (hl : 0 ≤ M) (hu : M ≤ F) (hm : M ≤ V*N) (hc : F-M ≤ V*(1-N)) :
    |M/F-N| ≤ (V-F)/V := by
  rw [div_sub' hf.ne',abs_div,abs_of_pos hf,div_le_div_iff₀ hf hv,
    ← abs_of_pos hv,← abs_mul,abs_of_pos hv,abs_le]
  have hx := sub_nonneg.mpr hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc hf.le,mul_nonneg hx hl]
  · linarith only [mul_le_mul_of_nonneg_right hm hf.le,mul_le_mul_of_nonneg_right hu hx]

theorem joint_complement (e h b : ℕ) (B : ℕ → Prop) :
    deep e h b - joint e h b B = joint e h b (fun i => ¬ B i) := by
  unfold joint deep
  rw [(pre e).split (fun w => h ≤ index w b) (fun w => B (excess h b w)),add_sub_cancel_left]
theorem limit_complement (e h : ℕ) (B : ℕ → Prop) :
    1 - limitLaw e h B = limitLaw e h (fun i => ¬ B i) := by
  apply sub_eq_of_eq_add; rw [add_comm]
  exact ((pair e h).total_split (fun z => B (extra z))).symm

def discrepancy (e h b : ℕ) := mainC (e+2*h) * q (e+2*h)^b - deep e h b
def tv (e h b : ℕ) := variation (givenDeep e h b) (limitLaw e h)

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem distance_bound (b : ℕ) (B : ℕ → Prop) :
    |givenDeep e h b B - limitLaw e h B| ≤
      discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) := by
  apply compare_complement (deep_pos he hh b) (mul_pos (mainC_pos _) (pow_pos (qpos _) _))
    (signed he hh b) (joint_nn _ _ _ _) (joint_le _ _ _ _) (dominated he hh _ _)
  rw [joint_complement,limit_complement]
  exact dominated he hh _ _

theorem tv_upper (b : ℕ) :
    tv e h b ≤ discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) :=
  variation_le (distance_bound he hh b)

theorem tv_lower {b : ℕ} {B : ℕ → Prop} (ht : ∀ i, B i → i < 2*(b+1)) :
    discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) * limitLaw e h B ≤ tv e h b := by
  have hp := deep_pos he hh b
  have hd := signed he hh b
  apply le_trans _ (le_variation (distance_bound he hh b) B)
  apply le_trans _ (le_abs_self _)
  rw [givenDeep,low he hh ht,div_sub' hp.ne',← sub_mul,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hd) (limit_nn _ _ _)) hp hd

end Levels.Path
