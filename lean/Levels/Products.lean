import Levels.Half

noncomputable section

open Finset

namespace Levels.Mat

def gprod (n : ℕ) := ∏ i ∈ range n, (1-x^(i+1))
def D (d : ℕ) := ∏ i ∈ range d, (1-Q^(i+1))
def A (u : ℝ) (d : ℕ) := ∏ i ∈ range d, (1-u*Q^i)

@[simp] theorem gzero : gprod 0 = 1 := by simp [gprod]
@[simp] theorem Dzero : D 0 = 1 := by simp [D]
@[simp] theorem Azero (u : ℝ) : A u 0 = 1 := by simp [A]

theorem gstep (n : ℕ) : gprod (n+1) = gprod n * (1-x^(n+1)) := prod_range_succ _ n
theorem Dstep (n : ℕ) : D (n+1) = D n * (1-Q^(n+1)) := prod_range_succ _ n
theorem Astep (u : ℝ) (n : ℕ) : A u (n+1) = A u n * (1-u*Q^n) := prod_range_succ _ n
theorem Astart (u : ℝ) (n : ℕ) : A u (n+1) = (1-u) * A (u*Q) n := by
  rw [A,prod_range_succ',A]
  simp only [pow_succ',pow_zero,mul_one,mul_assoc]
  rw [mul_comm]

theorem gpos (n : ℕ) : 0 < gprod n :=
  prod_pos fun _ _ => sub_pos.mpr (xpow_lt (Nat.succ_pos _))

theorem Dpos (n : ℕ) : 0 < D n :=
  prod_pos fun _ _ => sub_pos.mpr (Qpow_lt (Nat.succ_pos _))

theorem ganti : Antitone gprod := by
  apply antitone_nat_of_succ_le
  intro n
  rw [gstep]
  exact mul_le_of_le_one_right (gpos _).le (sub_le_self _ (xpow _).le)

theorem Danti : Antitone D := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Dstep]
  exact mul_le_of_le_one_right (Dpos _).le (sub_le_self _ (Qpow _).le)

theorem gle (n : ℕ) : gprod n ≤ 1 := (ganti (Nat.zero_le _)).trans_eq gzero
theorem Dle (n : ℕ) : D n ≤ 1 := (Danti (Nat.zero_le _)).trans_eq Dzero

theorem Apos {u : ℝ} (hu : u < 1) (d : ℕ) : 0 < A u d :=
  prod_pos fun i _ => sub_pos.mpr
    ((mul_lt_of_lt_one_left (Qpow i) hu).trans_le (Qpow_le i))

theorem Aanti {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : Antitone (A u) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [Astep]
  exact mul_le_of_le_one_right (Apos hu' _).le (sub_le_self _ (mul_nonneg hu (Qpow _).le))

theorem glower_tail (k : ℕ) :
    3/8 * (3/4+x^(k+2)) ≤ gprod (k+2) := by
  induction k with
  | zero => norm_num [gstep,x]
  | succ k ih =>
    rw [show k+1+2 = k+2+1 by omega,gstep]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih
      (sub_nonneg.mpr (xpow_le (k+2+1))))
    rw [pow_succ x (k+2)]
    have hh : x^(k+2) ≤ (1:ℝ)/4 :=
      (pow_le_pow_of_le_one xpos.le xlt.le (show 2 ≤ k+2 by omega)).trans_eq x2
    have hp := xpow (k+2)
    unfold x at *
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

theorem glower (k : ℕ) : 1/4 < gprod k := by
  have hh := ganti (show k ≤ k+2 by omega)
  have hp := xpow (k+2)
  linarith [glower_tail k]

end Levels.Mat
