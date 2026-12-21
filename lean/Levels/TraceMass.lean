import Levels.Distribution
import Levels.Samples

noncomputable section

open Finset

namespace Levels

open Filter Topology
open scoped Classical

namespace Mass
variable {α β : Type} (μ : Mass α) (f : α → β)

def map : Mass β where
  w j := μ.prob (fun i => f i = j)
  nn _ := μ.nn_prob _
  total := by simpa only [true_and,μ.all] using μ.sum_of_fibers f (fun _ => True)

theorem map_prob (P : β → Prop) :
    (μ.map f).prob P = μ.prob (fun i => P (f i)) := by
  rw [← (μ.sum_of_fibers f (fun i => P (f i))).tsum_eq,prob]
  apply tsum_congr
  intro j
  by_cases h : P j
  · rw [pay_yes h]
    exact μ.congr fun _ _ => ⟨fun h' => ⟨h'.symm ▸ h,h'⟩,And.right⟩
  · rw [pay_no h]
    symm
    apply μ.none
    exact fun _ _ hp => h (hp.2 ▸ hp.1)

def uniform (α : Type) [Finite α] [Nonempty α] : Mass α where
  w _ := (Nat.card α : ℝ)⁻¹
  nn _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    letI := Fintype.ofFinite α
    have ht := hasSum_fintype (fun _ : α => (Nat.card α : ℝ)⁻¹)
    have hpos : 0 < (Nat.card α : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    simpa only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      mul_inv_cancel₀ hpos.ne'] using ht

theorem uniform_prob [Finite α] [Nonempty α] (P : α → Prop) :
    (uniform α).prob P = frequency P := by
  letI := Fintype.ofFinite (Subtype P)
  let v := fun a => pay (P a) ((uniform α).w a)
  have ht : ∑' i : Subtype P, v i.val = (uniform α).prob P :=
    Subtype.val_injective.tsum_eq (fun i hi => ⟨⟨i,(pay_ne hi).1⟩,rfl⟩)
  rw [← ht,tsum_fintype,frequency,number]
  simp only [v,fun i : Subtype P => pay_yes i.property,uniform,sum_const,card_univ,
    nsmul_eq_mul,← Nat.card_eq_fintype_card,div_eq_mul_inv]

theorem l1 {ν : Mass α} {δ : ℝ}
    (hs : HasSum (fun i => |μ.w i - ν.w i|) δ) (P : α → Prop) :
    |μ.prob P - ν.prob P| ≤ δ / 2 := by
  let N := fun i => ¬P i
  let d (i) := (pay (P i) (μ.w i) - pay (P i) (ν.w i)) -
    (pay (N i) (μ.w i) - pay (N i) (ν.w i))
  have ht : HasSum d ((μ.prob P - ν.prob P) - (μ.prob N - ν.prob N)) :=
    ((μ.summable P).hasSum.sub (ν.summable P).hasSum).sub
      ((μ.summable N).hasSum.sub (ν.summable N).hasSum)
  have ha : ∀ i, |d i| = |μ.w i - ν.w i| := by
    intro i
    by_cases h : P i <;> simp [d,N,pay,h,abs_sub_comm]
  have hm := μ.total_split P
  have hn := ν.total_split P
  change μ.prob P + μ.prob N = 1 at hm
  change ν.prob P + ν.prob N = 1 at hn
  have hx : 2*(μ.prob P - ν.prob P) = ∑' i, d i := by rw [ht.tsum_eq]; linarith
  rw [le_div_iff₀ zero_lt_two,mul_comm,← abs_of_pos (zero_lt_two : (0:ℝ)<2),← abs_mul,hx]
  apply abs_le.mpr
  have hl := hs.neg
  constructor
  · rw [← hl.tsum_eq]
    exact hl.summable.tsum_le_tsum (fun i => by rw [← ha]; exact neg_abs_le _) ht.summable
  · rw [← hs.tsum_eq]
    exact ht.summable.tsum_le_tsum (fun i => by rw [← ha]; exact le_abs_self _) hs.summable
end Mass

end Levels
