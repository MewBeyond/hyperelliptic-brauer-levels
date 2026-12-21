import Levels.UpRadical
import Levels.DownRadical
import Levels.BorderBijection

noncomputable section

open Finset

namespace Levels.Mat

open scoped Classical

def total (n : ℕ) := Nat.card (Form n)

def tally (n j : ℕ) := number (fun A : Form n => nullity A = j)

def good (n j : ℕ) := number (fun z : Form n × Row n =>
  nullity z.1 = j ∧ z.2 ∈ LinearMap.range z.1.val)

def bad (n j : ℕ) := number (fun z : Form n × Row n =>
  nullity z.1 = j ∧ z.2 ∉ LinearMap.range z.1.val)

theorem all_pairs (n j : ℕ) : good n j + bad n j = tally n j * 2^n := by
  have h := number_part (fun z : Form n × Row n => nullity z.1 = j)
    (fun z => z.2 ∈ LinearMap.range z.1.val)
  let e : {z : Form n × Row n // nullity z.1 = j} ≃
      {A : Form n // nullity A = j} × Row n :=
    { toFun z := (⟨z.val.1,z.property⟩,z.val.2)
      invFun z := ⟨(z.1.val,z.2),z.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [show good n j + bad n j = _ from h.symm,number,Nat.card_congr e,
    Nat.card_prod,count_rows]
  rfl

theorem good_count (n j : ℕ) : good n j * 2^j = tally n j * 2^n := by
  let U := {A : Form n // nullity A = j}
  letI := Fintype.ofFinite U
  let e : {z : Form n × Row n // nullity z.1 = j ∧ z.2 ∈ LinearMap.range z.1.val} ≃
      Σ A : U, ↥(LinearMap.range A.val.val) :=
    { toFun z := ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
      invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold good number
  rw [Nat.card_congr e,Nat.card_sigma,sum_mul]
  have hh : ∀ A : U, Nat.card ↥(LinearMap.range A.val.val) * 2^j = 2^n := by
    intro A
    have he := balance A.val
    rw [A.property] at he
    rw [cardBit,← pow_add,he]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

theorem step_count (n j : ℕ) :
    tally (n+1) j = (if j = 0 then 0 else good n (j-1)) + bad n (j+1) := by
  let P : Form n × Row n → Prop := fun z => nullity (border z.1 z.2) = j
  let Q : Form n × Row n → Prop := fun z => z.2 ∈ LinearMap.range z.1.val
  have he : tally (n+1) j = number P :=
    (Nat.card_congr (Equiv.subtypeEquivOfSubtype
      (p := fun A => nullity A = j) (borderEquiv n))).symm
  rw [he,number_part P Q]
  congr 1
  · split
    next hz =>
      letI : IsEmpty {z // P z ∧ Q z} := ⟨by
        rintro ⟨z,hp,hq⟩
        have hu := up (A := z.1) hq
        unfold P at hp
        omega⟩
      exact Nat.card_of_isEmpty
    next hz =>
      apply number_congr
      intro z
      by_cases h : Q z
      · have hu := up (A := z.1) h
        change (nullity (border z.1 z.2) = j ∧ Q z) ↔ nullity z.1 = j-1 ∧ Q z
        rw [hu,and_iff_left h,and_iff_left h]
        omega
      · exact iff_of_false (fun a => h a.2) (fun a => h a.2)
  · apply number_congr
    intro z
    by_cases h : Q z
    · exact iff_of_false (fun a => a.2 h) (fun a => a.2 h)
    · have hu := down (A := z.1) h
      change (nullity (border z.1 z.2) = j ∧ ¬ Q z) ↔ nullity z.1 = j+1 ∧ ¬ Q z
      rw [and_iff_left h,and_iff_left h,← hu]
      omega

end Levels.Mat
