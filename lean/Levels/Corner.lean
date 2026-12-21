import Levels.Factor

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem D_mul (l a : ℕ) : D l * D a ≤ D (l+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Dstep,← mul_assoc,← add_assoc,Dstep (l+a)]
    apply le_trans (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (Qpow_le _)))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_of_le_one Qpos.le Qlt.le (by omega : a+1 ≤ l+a+1)) 1) (Dpos _).le

theorem corner {h a : ℕ} (ha : a ≤ h) (l : ℕ) :
    gate (h+l) a ≤ gate l 0 * gate h a := by
  rw [gate,if_pos (by omega),gate,if_pos (Nat.zero_le l),Nat.sub_zero,
    gate,if_pos ha,one_div,one_div,one_div,← mul_inv,
    show h+l-a = l+(h-a) by omega]
  simpa only [one_div] using
    one_div_le_one_div_of_le (mul_pos (Dpos _) (Dpos _)) (D_mul l (h-a))

theorem up_nonempty (h : ℕ) (w u : Word) (hw : w ≠ []) :
    height (up h w ++ u) = h + height w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons i w => simp [up]; omega

theorem raise_ineq {e : ℕ} (he : e ≤ 1) (h : ℕ) (p v : Word)
    (hp : p ≠ []) (hv : height v ≤ h) :
    W (t e) (up h p ++ v) ≤
      q (e+2*h) ^ p.length * W (t (e+2*h)) p * (gate h (height v) * W (t e) v) := by
  induction p with
  | nil => exact False.elim (hp rfl)
  | cons i p ih =>
    change W (t e) ((i+h) :: (up h p ++ v)) ≤ _
    rw [W_head,show i+h+1 = h+(i+1) by omega,block_eq he,
      show e+2*(h+(i+1)) = e+2*h+2*(i+1) by omega,q_shift (e+2*h),
      W_head,List.length_cons,pow_succ]
    have hx := mul_nonneg (qpos (e+2*h)).le (block_nn (tpos (e+2*h)).le (i+1))
    by_cases hw : p = []
    · subst p
      change _ * gate _ (height v) * W _ v ≤ _
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (corner hv (i+1)) hx)
        (Wnn (tpos e).le _)).trans_eq ?_
      simp only [List.length_nil,pow_zero,W_empty,height_nil]
      ring
    · rw [up_nonempty h p v hw,up_gate]
      refine (mul_le_mul_of_nonneg_left (ih hw)
        (mul_nonneg hx (gate_nn _ _))).trans_eq ?_
      ring

end Levels.Path
