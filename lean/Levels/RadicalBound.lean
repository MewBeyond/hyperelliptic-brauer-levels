import Levels.Normalize
import Levels.Grassmann

noncomputable section

open Finset

namespace Levels.Mat

theorem exact_term (k n l : ℕ) :
    grass (k+l) k * law (k+n) (k+l) =
    q k * (gprod (k+n)/(gprod k*gprod n)) * law n l := by
  by_cases he : ∃ d, n = l + 2*d
  · obtain ⟨d,rfl⟩ := he
    rw [← Nat.add_assoc, kernel (k+l) d,kernel,grass,entry,entry,Nat.add_sub_cancel_left]
    have h1 := gpos (k+l)
    have h2 := gpos k
    have h3 := gpos l
    have h4 := Dpos d
    have h5 := gpos (l+2*d)
    field_simp
    nlinarith only [congrArg (fun z => z * gprod (k+l+2*d)) (q_add k l)]
  · have h1 : law n l = 0 := by_contra fun hn => he (kernel_support hn)
    have h2 : law (k+n) (k+l) = 0 := by
      by_contra hn
      obtain ⟨a,ha⟩ := kernel_support hn
      exact he ⟨a,by omega⟩
    simp [h1,h2]

theorem grass_moment (k n : ℕ) :
    ∑ l ∈ range (n+1), grass (k+l) k * law (k+n) (k+l) =
      q k * (gprod (k+n)/(gprod k*gprod n)) := by
  simp only [exact_term,← mul_sum,sum_law,mul_one]

theorem radical_bound (n k : ℕ) : (∑' l, law n (k+l)) ≤ 4*q k := by
  have ht : ∀ j ∉ range (n-k+1), law n (k+j) = 0 := by
    intro j hj
    exact out (by have := mt mem_range.mpr hj; omega)
  rw [tsum_eq_sum ht]
  by_cases hh : k ≤ n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [Nat.add_sub_cancel_left]
    calc
      _ ≤ ∑ l ∈ range (d+1), grass (k+l) k * law (k+d) (k+l) :=
        sum_le_sum fun l _ => le_mul_of_one_le_left (law_nonneg _ _) (grass_ge (by omega))
      _ ≤ _ := by
        rw [grass_moment,mul_comm 4]
        have he := ratio_bound (k+d) k
        rw [Nat.add_sub_cancel_left] at he
        exact mul_le_mul_of_nonneg_left he (qpos _).le
  · rw [sum_eq_zero (fun l _ => out (by omega : n < k+l))]
    exact mul_nonneg (by norm_num) (qpos _).le

theorem point_bound (n j : ℕ) : law n j ≤ 4*q j := by
  by_cases hn : law n j = 0
  · rw [hn]; exact mul_nonneg (by norm_num) (qpos _).le
  obtain ⟨d,rfl⟩ := kernel_support hn
  clear hn
  rw [kernel,entry]
  have hg : gprod (j+2*d) ≤ D d := by
    refine (ganti (show 2*d ≤ j+2*d by omega)).trans ?_
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, gstep (2*d+1), Dstep,
        show 2*d+1+1 = 2*(d+1) by omega,xpow_two]
      exact mul_le_mul_of_nonneg_right
        ((ganti (Nat.le_succ _)).trans ih) (sub_nonneg.mpr (Qpow_le _))
  rw [div_le_iff₀ (mul_pos (gpos _) (Dpos _))]
  have he : gprod (j+2*d) ≤ 4 * gprod j * D d := by
    apply hg.trans
    exact le_mul_of_one_le_left (Dpos _).le (by linarith [glower j])
  nlinarith only [mul_le_mul_of_nonneg_left he (qpos j).le]

end Levels.Mat
