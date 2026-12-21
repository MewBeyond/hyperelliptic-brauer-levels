import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

noncomputable section

open Finset

namespace Levels

def multiples (G : Type) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom n).range

abbrev layer (G : Type) [AddCommGroup G] (b : ℕ) := multiples G (2^b)

variable {G : Type} [AddCommGroup G]

theorem mem_mult {x : G} {n : ℕ} : x ∈ multiples G n ↔ ∃ y, n • y = x := Iff.rfl

def residueOrder (n : ℕ) (x : G) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' (multiples G n) x)

abbrev trajectory (x : G) (b : ℕ) := residueOrder (2^b) x

theorem residue_dvd {n k : ℕ} {x : G} :
    residueOrder n x ∣ k ↔ k • x ∈ multiples G n := by
  rw [residueOrder, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem residue_dvd_int {n : ℕ} {c : ℤ} {x : G} :
    (residueOrder n x : ℤ) ∣ c ↔ c • x ∈ multiples G n := by
  rw [residueOrder, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem order_one {G : Type} [AddCommGroup G] {x : G} :
    addOrderOf x = 1 ↔ x = 0 := by
  have h : addOrderOf x ∣ 1 ↔ x = 0 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, one_smul]
  exact Nat.dvd_one.symm.trans h

@[simp] theorem residue_one {n : ℕ} {x : G} :
    residueOrder n x = 1 ↔ x ∈ multiples G n := by
  rw [← Nat.dvd_one, residue_dvd, one_smul]

theorem residue_order_pos [Finite G] (n : ℕ) (x : G) : 0 < residueOrder n x :=
  addOrderOf_pos _

theorem layer_zero (x : G) : x ∈ layer G 0 :=
  ⟨x, by simp⟩

theorem layer_anti {i j : ℕ} (h : i ≤ j) : layer G j ≤ layer G i := by
  rintro x ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 h
  exact ⟨k • y, by simp only [nsmulAddMonoidHom_apply, hk, mul_smul]⟩

end Levels
