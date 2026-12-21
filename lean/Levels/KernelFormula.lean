import Levels.Uniform
import Levels.FiniteKernel

noncomputable section

open Finset

namespace Levels.Mat

theorem holding (j : ℕ) : law j j = q j := by
  induction j with
  | zero => rw [start,qzero]
  | succ j ih => rw [law_step,ih,out (show j < j+2 by omega),zero_mul,add_zero,qstep]

theorem kernel (j l : ℕ) : law (j+2*l) j = entry j l := by
  induction l generalizing j with
  | zero => simp [diag,holding]
  | succ l ih =>
    induction j with
    | zero =>
      rw [show 0+2*(l+1) = 1+2*l+1 by omega,law_zero, ih,origin_step]
    | succ j hj =>
      rw [show j+1+2*(l+1) = j+2*(l+1)+1 by omega,law_step,hj,
        show j+2*(l+1) = j+2+2*l by omega,ih (j+2),entry_step]

theorem wrong_parity (n j : ℕ) (h : n % 2 ≠ j % 2) : law n j = 0 := by
  induction n generalizing j with
  | zero => exact out (by omega)
  | succ n ih =>
    cases j with
    | zero => rw [law_zero,ih 1 (by omega),zero_mul]
    | succ j =>
      rw [law_step,ih j (by omega),ih (j+2) (by omega),zero_mul,zero_mul,zero_add]

theorem kernel_support {n j : ℕ} (h : law n j ≠ 0) : ∃ l, n = j + 2*l := by
  have hm : j ≤ n := le_of_not_gt (mt out h)
  have hp : n % 2 = j % 2 := by_contra fun hn => h (wrong_parity _ _ hn)
  exact ⟨(n-j)/2,by omega⟩

theorem forms_card (n : ℕ) : total n = 2 ^ n.choose 2 := by
  induction n with
  | zero =>
    have h : Subsingleton (Form 0) := by
      constructor
      intro A B
      apply Subtype.ext
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      rw [show x = 0 from Subsingleton.elim _ _,map_zero,map_zero]
    rw [show Nat.choose 0 2 = 0 by decide,pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨h,⟨0⟩⟩
  | succ n ih =>
    unfold total at *
    rw [forms_succ,count_rows,ih,Nat.choose_succ_succ' n 1,Nat.choose_one_right,
      pow_add,mul_comm]

end Levels.Mat
