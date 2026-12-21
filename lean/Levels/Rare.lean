import Levels.JointLaw

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

variable {g e : ℕ} {S : Batch g} {δ : ℝ}
    (hg : 2 ≤ g) (ha : S.Arithmetic) (hs : S.SequenceBound e δ) {h : ℕ} (hh : 0 < h)
include hg ha hs hh

theorem probability (b : ℕ) :
    |S.deepProb h b - mainC (e+2*h)*q (e+2*h)^b| ≤
      δ + budget (e+2*h)*q (e+2*h+2)^b :=
  (abs_sub_le _ (deep e h b) _).trans
    (add_le_add (deep_transfer hg ha hs h b) (deep_estimate hs.parity hh b))

theorem next_term (b : ℕ) :
    |(mainC (e+2*h)*q (e+2*h)^b - S.deepProb h b) - second (e+2*h)*q (e+2*h+2)^b| ≤
      δ + secondaryError (e+2*h)*q (e+2*h+4)^b := by
  refine (abs_sub_le _ (discrepancy e h b) _).trans
    (add_le_add ?_ (two_terms hs.parity hh b))
  rw [discrepancy,sub_sub_sub_cancel_left,abs_sub_comm]
  exact deep_transfer hg ha hs _ _

theorem low_order {b : ℕ} {B : ℕ → Prop} (ht : ∀ i, B i → i < 2*(b+1)) :
    |S.jointProb h b B - mainC (e+2*h)*q (e+2*h)^b*limitLaw e h B| ≤ δ := by
  rw [← low hs.parity hh ht]
  exact excess_transfer hg ha hs _ _ _

theorem positive {b : ℕ} (hd : δ ≤ entrance (e+2*h)*q (e+2*h)^b/2) :
    0 < S.deepProb h b := by
  have hl := deep_lower hs.parity hh b
  have hp := mul_pos (entrance_pos (e+2*h)) (pow_pos (qpos (e+2*h)) b)
  linarith only [hl,hp,hd,(abs_le.mp (deep_transfer hg ha hs h b)).1]

theorem conditional_transfer {b : ℕ} (hp : 0 < S.deepProb h b) (B : ℕ → Prop) :
    |S.condLaw h b B - givenDeep e h b B| ≤
      2*δ/(entrance (e+2*h)*q (e+2*h)^b) := by
  haveI := hs.finite
  refine (perturb (deep_pos hs.parity hh b) hp (S.joint_nn h b B) (S.joint_le h b B)
    (excess_transfer hg ha hs h b B) (deep_transfer hg ha hs h b)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg zero_lt_two.le hs.nn)
    (mul_pos (entrance_pos _) (pow_pos (qpos _) _)) (deep_lower hs.parity hh b)

theorem conditional {b : ℕ} (hp : 0 < S.deepProb h b) :
    S.condTV e h b ≤ 2*δ/(entrance (e+2*h)*q (e+2*h)^b) +
      2*budget (e+2*h)/entrance (e+2*h)*t (e+2*h)^b := by
  apply variation_le
  intro B
  exact (abs_sub_le _ (givenDeep e h b B) _).trans
    (add_le_add (conditional_transfer hg ha hs hh hp B)
      (conditional_estimate hs.parity hh b B))

omit hh in
theorem period_probability {a : ℕ} (h : 0 < a) (b : ℕ) :
    |S.anyPeriod a b - mainC (e+2)*q (e+2)^(b+a-1)| ≤
      δ + budget (e+2)*q (e+4)^(b+a-1) := by
  rw [period hg ha h]
  exact probability hg ha hs (Nat.succ_pos 0) _

end Levels.Batch
