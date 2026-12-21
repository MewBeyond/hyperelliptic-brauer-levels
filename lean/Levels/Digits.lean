import Levels.Tables
import Levels.Limits

noncomputable section

open Finset

namespace Levels

open Mat

namespace Digits

/-- Countably supported realizations of a sequence of independent counts. -/
abbrev Space := {a : ℕ → ℕ // ∃ d, Ends a d}
abbrev Box (d : ℕ) := {a : ℕ → ℕ // Ends a d}

def appendOne (n : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => a j

def omitOne (a : ℕ → ℕ) := fun i => a (i+1)

theorem ends_cons {n d : ℕ} {a : ℕ → ℕ} (h : Ends a d) :
    Ends (appendOne n a) (d+1) := by
  rintro (_|i) hi
  · omega
  · exact h _ (by omega : d ≤ i)

theorem ends_tail {d : ℕ} {a : ℕ → ℕ} (h : Ends a d) :
    Ends (omitOne a) (d-1) :=
  fun i hi => h _ (show d ≤ i+1 by omega)

def splitBox (d : ℕ) : (ℕ × Box d) ≃ Box (d+1) where
  toFun z := ⟨appendOne z.1 z.2.val,ends_cons z.2.property⟩
  invFun v := (v.val 0,⟨omitOne v.val,ends_tail v.property⟩)
  left_inv _ := rfl
  right_inv v := Subtype.ext (by funext i; cases i <;> rfl)

def split : (ℕ × Space) ≃ Space where
  toFun z := ⟨appendOne z.1 z.2.val,by
    obtain ⟨d,hd⟩ := z.2.property
    exact ⟨d+1,ends_cons hd⟩⟩
  invFun v := (v.val 0,⟨omitOne v.val,by
    obtain ⟨d,hd⟩ := v.property
    exact ⟨d-1,ends_tail hd⟩⟩)
  left_inv _ := rfl
  right_inv v := Subtype.ext (by funext i; cases i <;> rfl)

def factor (u : ℝ) (a : ℕ → ℕ) (d : ℕ) :=
  ∏ i ∈ range d, (u*Q^i)^a i

theorem factor_step (u : ℝ) (a : ℕ → ℕ) (n d : ℕ) :
    factor u (appendOne n a) (d+1) = u^n * factor (u*Q) a d := by
  rw [factor,prod_range_succ',factor,mul_comm]
  simp only [appendOne,pow_zero,mul_one,pow_succ' Q,mul_assoc]

theorem factor_extend (u : ℝ) {a : ℕ → ℕ} {d k : ℕ} (hd : Ends a d) (hk : d ≤ k) :
    factor u a d = factor u a k := by
  apply prod_subset (range_mono hk)
  intro i _ hi
  rw [hd i (by have := mt mem_range.mpr hi; omega),pow_zero]

def weight (u : ℝ) (a : Space) := factor u a.val (cutoff a.val)
def size (a : Space) := massLog a.val

theorem weight_eq (u : ℝ) (a : Space) {d : ℕ} (hd : Ends a.val d) :
    weight u a = factor u a.val d := by
  exact (factor_extend u (cutoff_spec a.property) (le_max_left _ d)).trans
    (factor_extend u hd (le_max_right _ _)).symm

theorem weight_step (u : ℝ) (n : ℕ) (a : Space) :
    weight u (split (n,a)) = u^n * weight (u*Q) a := by
  obtain ⟨d,hd⟩ := a.property
  rw [weight_eq _ _ (show Ends (split (n,a)).val (d+1) from ends_cons hd),weight_eq _ _ hd]
  exact factor_step _ _ _ _

theorem factor_nn {u : ℝ} (hu : 0 ≤ u) (a : ℕ → ℕ) (d : ℕ) : 0 ≤ factor u a d :=
  prod_nonneg fun _ _ => pow_nonneg (mul_nonneg hu (Qpow _).le) _

theorem size_eq (a : Space) : size a = ∑ i ∈ range (cutoff a.val), a.val i := by
  simp [size,massLog,block]

end Digits

end Levels
