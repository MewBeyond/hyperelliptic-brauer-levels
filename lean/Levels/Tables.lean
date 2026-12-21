import Levels.Extinction

noncomputable section

open Finset

namespace Levels

def block (w : ℕ → ℕ) (b a : ℕ) := ∑ i ∈ range a, w (b+i)

def table (w : ℕ → ℕ) (a b : ℕ) : ℕ :=
  2 ^ block w b a - 2 ^ block w b (a-1)

def massLog (w : ℕ → ℕ) : ℕ := block w 0 (cutoff w)

theorem block_step (w : ℕ → ℕ) (b a : ℕ) :
    block w b (a+1) = w b + block w (b+1) a := by
  unfold block
  rw [sum_range_succ', add_comm, Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show b + (i+1) = b+1+i by omega]

variable {G : Type} [AddCommGroup G]

theorem killed_count [Finite G] (a b : ℕ) :
    countAt b (fun x : G => (2^a : ℕ) • x = 0) = 2 ^ block (width G) b a := by
  induction a generalizing b with
  | zero =>
    have hh : countAt b (fun x : G => (2^0 : ℕ) • x = 0) = number (fun x : G => x = 0 ∧ True) := by
      apply number_congr
      intro x
      simp
      rintro rfl
      exact AddSubgroup.zero_mem _
    rw [hh, number_single]
    simp [block]
  | succ a ih =>
    rw [block_step, pow_add 2 (width G b), ← ih, ← double_count]
    apply countAt_eq
    intro x _
    rw [← mul_smul, ← pow_succ]

theorem period_succ {x : G} {a : ℕ} :
    addOrderOf x = 2^(a+1) ↔ (2^(a+1) : ℕ) • x = 0 ∧ (2^a : ℕ) • x ≠ 0 := by
  rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro h
    rw [h]
    exact ⟨dvd_refl _, fun hd => (by omega : ¬ a+1 ≤ a)
      ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd)⟩
  · rintro ⟨hd,hn⟩
    obtain ⟨j,hj,hx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rw [hx, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hn
    rw [hx, show j = a+1 by omega]

theorem exact_count [Finite G] (a b : ℕ) (ha : 0 < a) :
    countAt b (fun x : G => addOrderOf x = 2^a) = table (width G) a b := by
  cases a with
  | zero => omega
  | succ a =>
    unfold table
    rw [Nat.add_sub_cancel, ← killed_count, ← killed_count]
    unfold countAt
    rw [← number_diff _ _ (fun x h => ⟨h.1, by
      change (2^(a+1) : ℕ) • x = 0
      have ht : (2^a : ℕ) • x = 0 := h.2
      rw [pow_succ', mul_smul, ht, smul_zero]⟩)]
    apply number_congr
    intro x
    dsimp only
    rw [period_succ]
    by_cases hb : x ∈ layer G b <;> simp [hb]

end Levels
