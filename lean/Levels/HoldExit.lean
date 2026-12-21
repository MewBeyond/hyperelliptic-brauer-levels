import Levels.TwoTerms

noncomputable section

namespace Levels.Path

open Mat

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem land_lower (b : ℕ) : deep e h b * q (e+2*h) ≤ atom e h (b+1) := by
  have hs := (deep_series e h b).mul_right (q (e+2*h))
  have ht := (pre e).tail (fun w => index w b) h (fun w => index w (b+1) = h)
  have ha : (pre e).prob (fun w => index w (b+1) = h ∧ h ≤ index w b) =
      atom e h (b+1) := (pre e).congr fun _ hw =>
        ⟨And.left,fun hp => ⟨hp,hp.ge.trans (pre_sorted hw (Nat.le_succ b))⟩⟩
  rw [ha] at ht
  rw [← hs.tsum_eq,← ht.tsum_eq]
  apply hs.summable.tsum_le_tsum _ ht.summable
  intro i
  have hl := strong (level (e := e) hh) i
  rw [show e+2*h+2*i=e+2*(h+i) by omega,← post_first he] at hl
  refine (mul_le_mul_of_nonneg_left hl (atom_nn e (h+i) b)).trans ?_
  rw [← restart he (show 0 < h+i by omega)]
  exact (pre e).mono fun _ _ hp => hp.symm

theorem run_lower (b k : ℕ) :
    deep e h b * q (e+2*h)^(k+1) ≤ atom e h (b+(k+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using land_lower he hh b
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    refine le_trans ?_ (land_lower he hh _)
    apply mul_le_mul_of_nonneg_right _ (qpos _).le
    exact ih.trans ((pre e).mono fun _ _ hp => hp.ge)

theorem exit_lower (b : ℕ) :
    (1-q (e+2*h))*atom e h b ≤ deep e h b - deep e h (b+1) := by
  rw [← mixed_start,mixed_step he h b hh,forward_self he,deep_split e h b]
  linarith only [mixed_le e h b (h+1)]

theorem later_exit (b k : ℕ) :
    (1-q (e+2*h))*q (e+2*h)^(k+1)*deep e h b ≤
      deep e h (b+(k+1)) - deep e h (b+(k+1)+1) := by
  rw [mul_assoc,mul_comm (q _ ^ _)]
  exact (mul_le_mul_of_nonneg_left (run_lower he hh b k) (sub_nonneg.mpr (qle _))).trans
    (exit_lower he hh _)

end Levels.Path
