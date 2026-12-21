import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

open Finset

namespace Levels.Mat

def x : ℝ := 1/2
def Q : ℝ := 1/4
def q (j : ℕ) := x ^ j.choose 2
def t (s : ℕ) := x^(2*s+1)

theorem xpos : 0 < x := by norm_num [x]
theorem xlt : x < 1 := by norm_num [x]
theorem Qpos : 0 < Q := by norm_num [Q]
theorem Qlt : Q < 1 := by norm_num [Q]
theorem x2 : x^2 = Q := by norm_num [x,Q]

theorem xpow (j : ℕ) : 0 < x^j := pow_pos xpos _
theorem xpow_le (j : ℕ) : x^j ≤ 1 := pow_le_one₀ xpos.le xlt.le
theorem xpow_lt {j : ℕ} (hj : 0 < j) : x^j < 1 := pow_lt_one₀ xpos.le xlt hj.ne'
theorem Qpow (j : ℕ) : 0 < Q^j := pow_pos Qpos _
theorem Qpow_le (j : ℕ) : Q^j ≤ 1 := pow_le_one₀ Qpos.le Qlt.le
theorem Qpow_lt {j : ℕ} (hj : 0 < j) : Q^j < 1 := pow_lt_one₀ Qpos.le Qlt hj.ne'
theorem xpow_two (j : ℕ) : x^(2*j) = Q^j := by rw [pow_mul,x2]

theorem qpos (j : ℕ) : 0 < q j := xpow _
theorem qle (j : ℕ) : q j ≤ 1 := xpow_le _
@[simp] theorem qzero : q 0 = 1 := by simp [q]
@[simp] theorem qone : q 1 = 1 := by simp [q]
theorem tpos (j : ℕ) : 0 < t j := xpow _
theorem tlt (j : ℕ) : t j < 1 := xpow_lt (Nat.succ_pos _)
theorem qstep (j : ℕ) : q (j+1) = q j * x^j := by
  unfold q
  rw [Nat.choose_succ_succ' j 1,Nat.choose_one_right,pow_add,mul_comm]
theorem qnext (j : ℕ) : q (j+2) = q j * t j := by
  rw [qstep, qstep,mul_assoc,← pow_add,t,show j + (j+1) = 2*j+1 by omega]
theorem tnext (j : ℕ) : t (j+1) = t j * Q := by
  rw [t,t,show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add,x2]
theorem q_ratio (j : ℕ) : q (j+2) / q j = t j := by
  rw [qnext,mul_div_cancel_left₀ _ (qpos _).ne']

theorem qlt {s : ℕ} (hs : 2 ≤ s) : q s < 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [add_comm,qnext]
  exact (mul_le_of_le_one_left (tpos _).le (qle _)).trans_lt (tlt _)

theorem margin {s : ℕ} (hs : 2 ≤ s) : 4*q (s+4) < q (s+2) := by
  have ht : t (s+2) ≤ x^9 :=
    pow_le_pow_of_le_one xpos.le xlt.le (by omega : 9 ≤ 2*(s+2)+1)
  have hu : 4 * t (s+2) < 1 := by norm_num [x] at ht; linarith
  rw [qnext (s+2),← mul_assoc,mul_comm 4,mul_assoc]
  exact mul_lt_of_lt_one_right (qpos _) hu

end Levels.Mat
