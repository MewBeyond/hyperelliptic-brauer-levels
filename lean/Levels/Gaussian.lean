import Levels.Limits

noncomputable section

open Finset

namespace Levels.Mat

def gaussian (d j : ℕ) : ℝ := if j ≤ d then D d / (D j * D (d-j)) else 0
def blockWeight (u : ℝ) (j : ℕ) := u^j * Q^(j*(j-1))
def term (u : ℝ) (d j : ℕ) := gaussian d j * blockWeight u j / A u j

@[simp] theorem gaussian_zero (d : ℕ) : gaussian d 0 = 1 := by simp [gaussian,(Dpos _).ne']
@[simp] theorem gaussian_self (d : ℕ) : gaussian d d = 1 := by simp [gaussian,(Dpos _).ne']
@[simp] theorem block_zero (u : ℝ) : blockWeight u 0 = 1 := by simp [blockWeight]
@[simp] theorem term_zero (u : ℝ) (d : ℕ) : term u d 0 = 1 := by simp [term]

theorem term_out {j d : ℕ} (h : d < j) (u : ℝ) : term u d j = 0 := by
  simp [term,gaussian,h.not_ge]

theorem gaussian_nn (d j : ℕ) : 0 ≤ gaussian d j := by
  unfold gaussian
  split
  · exact (div_pos (Dpos _) (mul_pos (Dpos _) (Dpos _))).le
  · exact le_rfl

theorem block_nn {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ blockWeight u j :=
  mul_nonneg (pow_nonneg hu _) (Qpow _).le

theorem term_nn {u : ℝ} (hu : Admissible u) (d j : ℕ) : 0 ≤ term u d j :=
  div_nonneg (mul_nonneg (gaussian_nn _ _) (block_nn hu.1 _)) (Apos hu.lt _).le

theorem gaussian_step {d j : ℕ} (h : j ≤ d) :
    gaussian (d+1) (j+1) = gaussian d (j+1) + Q^(d-j) * gaussian d j := by
  by_cases he : j = d
  · subst d
    simp [gaussian,(Dpos _).ne']
  have hj : j+1 ≤ d := by omega
  unfold gaussian
  rw [if_pos (Nat.succ_le_succ h),if_pos hj,if_pos h,Nat.add_sub_add_right,
      Dstep,Dstep j]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j+1+k-j = k+1 by omega,show j+1+k-(j+1) = k by omega,Dstep k,
    show j+1+k+1 = j+1+(k+1) by omega,pow_add Q (j+1) (k+1)]
  have h1 := Dpos j
  have h2 := Dpos k
  have h3 := sub_pos.mpr (Qpow_lt (Nat.succ_pos j))
  have h4 := sub_pos.mpr (Qpow_lt (Nat.succ_pos k))
  field_simp
  ring

end Levels.Mat
