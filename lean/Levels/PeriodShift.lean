import Levels.TwoDirections

noncomputable section

open Finset

namespace Levels

theorem table_pos {w : ℕ → ℕ} {a : ℕ} (ha : 0 < a) (b : ℕ) :
    0 < table w a b ↔ 0 < w (b+a-1) := by
  cases a with
  | zero => omega
  | succ a =>
    have he (m n : ℕ) : 0 < m - n ↔ n < m := by omega
    simp only [table, block, Nat.add_sub_cancel, sum_range_succ,
      he, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
    rw [show b + (a+1) - 1 = b+a by omega]
    omega

variable {G : Type} [AddCommGroup G] {g : ℕ} {D : Marked G g}

theorem period_shift (hd : valid D) (hg : 2 ≤ g) (hs : Separates (D 0).ct)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    0 < survivors D a b ↔ witnesses D 2 (b+a-1) := by
  letI := (hd 0).finite
  rw [table_exact hd hg a b ha, table_pos ha, witness_iff hd hg]
  exact ⟨paired_width (hd 0).primary (hd 0).alt hs, fun h => by omega⟩

theorem width_floor {w : ℕ → ℕ} (hw : ∃ e, Ends w e) (hm : Antitone w)
    {k b : ℕ} (hk : k ≤ w b) : k * (b+1) ≤ massLog w := by
  by_cases hz : k = 0
  · simp [hz]
  have hb : b < cutoff w := by
    by_contra! hn
    have he := cutoff_spec hw b hn
    omega
  calc
    k * (b+1) = ∑ _ ∈ range (b+1), k := by simp [mul_comm]
    _ ≤ ∑ i ∈ range (b+1), w i := sum_le_sum fun i hi =>
      hk.trans (hm (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ ≤ ∑ i ∈ range (cutoff w), w i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hb) (fun _ _ _ => Nat.zero_le _)
    _ = massLog w := by simp [massLog,block]

theorem witness_floor (hd : valid D) (hg : 2 ≤ g) {k b : ℕ}
    (h : witnesses D k b) : k * (b+1) ≤ Nat.log 2 (Nat.card G) := by
  letI := (hd 0).finite
  have hp := (hd 0).primary
  rw [hp.log_size]
  exact width_floor hp.width_ends (fun _ _ => width_anti _ _) ((witness_iff hd hg _ _).mp h)

end Levels
