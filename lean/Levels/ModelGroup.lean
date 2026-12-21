import Levels.Cyclic
import Levels.ProductWidth

noncomputable section

open Finset

namespace Levels

/-- Finite direct product with multiplicities the adjacent column drops. -/
abbrev Shape (w : Trace) (e : ℕ) :=
  ∀ i : Fin e, Fin (w i - w (i.val+1)) → Cyc (i.val+1)

theorem sum_drop {w : Trace} (hm : Antitone w) (b e : ℕ) :
    ∑ i ∈ range e, (if b ≤ i then w i - w (i+1) else 0) =
      w b - w (max b e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,ih]
    split
    next he =>
      rw [max_eq_right he,max_eq_right (by omega : b ≤ e+1)]
      have ha : w e ≤ w b := hm he
      have hb : w (e+1) ≤ w e := hm (Nat.le_succ e)
      change w b - w e + (w e - w (e+1)) = w b - w (e+1)
      omega
    next he =>
      rw [max_eq_left (by omega : e ≤ b),max_eq_left (by omega : e+1 ≤ b),add_zero]

theorem shape_width {w : Trace} {e : ℕ} (hm : Antitone w) (he : Ends w e) :
    width (Shape w e) = w := by
  funext b
  unfold Shape
  rw [width_pi]
  simp only [width_pi, width_cyclic, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh := sum_drop hm b e
  rw [he _ (le_max_right b e),Nat.sub_zero,← Fin.sum_univ_eq_sum_range] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i _
  by_cases hi : b ≤ i.val <;> simp [Nat.lt_succ_iff,hi]

theorem shape_primary (w : Trace) (e : ℕ) : Primary (Shape w e) := by
  intro x
  refine ⟨e,?_⟩
  funext i j
  change (2^e : ℕ) • x i j = 0
  obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 2 (show i.val+1 ≤ e from i.isLt)
  rw [hz,mul_comm,mul_smul]
  have ht := addOrderOf_dvd_natCard (x i j)
  rw [Nat.card_zmod] at ht
  rw [addOrderOf_dvd_iff_nsmul_eq_zero.mp ht,smul_zero]

theorem shape_traces {w : Trace} {e : ℕ} (hm : Antitone w) (he : Ends w e)
    (P : Trace → Prop) :
    number (fun x : Shape w e => x ≠ 0 ∧ P (trajectory x)) = allTraces w P := by
  rw [count_traces (shape_primary w e),shape_width hm he]

end Levels
