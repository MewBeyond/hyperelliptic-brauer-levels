import Levels.CycleLabels
import Levels.Widths

noncomputable section

open Finset

namespace Levels.Roots

open Equiv Equiv.Perm

variable {g : ℕ} (σ : Perm (Letter g))

abbrev fixedSpace := LinearMap.ker (move σ - LinearMap.id)

theorem mem_fixed (x : Point g) :
    x ∈ fixedSpace σ ↔ ∀ i, x.val (σ i) = x.val i := by
  rw [fixedSpace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  constructor
  · intro h i
    have hx := congrArg (fun v : Point g => v.val (σ i)) h
    simpa using hx.symm
  · intro h
    ext i
    exact ((congrArg x.val (σ.apply_symm_apply i)).symm.trans (h (σ.symm i))).symm

def fixedSplit : FixedFull σ ≃ ↥(fixedSpace σ) × Bit where
  toFun x := (⟨proj g x.val,(mem_fixed σ _).mpr (fun i => by
    change x.val (σ i) + _ = x.val i + _
    rw [x.property])⟩,total g x.val)
  invFun z := ⟨fun i => z.1.val.val i + z.2, fun i =>
    congrArg (· + z.2) ((mem_fixed σ _).mp z.1.property i)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val i + total g x.val + total g x.val = x.val i
    rw [add_assoc,bitPair,add_zero]
  right_inv z := by
    have ht : total g (fun i => z.1.val.val i + z.2) = z.2 := by
      change ∑ i, (z.1.val.val i + z.2) = z.2
      rw [sum_add_distrib,zeroSum,oddMany,zero_add]
    apply Prod.ext _ ht
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change (z.1.val.val i + z.2) + total g (fun j => z.1.val.val j + z.2) = z.1.val.val i
    rw [ht,add_assoc,bitPair,add_zero]

theorem cycle_count :
    Module.finrank Bit ↥(fixedSpace σ) + 1 =
      Fintype.card (Function.fixedPoints σ) + σ.cycleType.card := by
  have hh := Nat.card_congr (fixedSplit σ)
  rw [fixed_card,Nat.card_prod,cardBit,Nat.card_zmod,← pow_succ] at hh
  have he := (Nat.pow_right_injective (by decide : 2 ≤ 2) hh).symm
  rw [he]
  simp [Label,cycleType]

theorem fixed_sign :
    (-1 : ℤˣ) ^ Module.finrank Bit ↥(fixedSpace σ) = σ.sign := by
  rw [sign_of_cycleType]
  have he := cycle_count σ
  rw [card_fixedPoints] at he
  have hc : σ.cycleType.sum ≤ Fintype.card (Letter g) := by
    rw [sum_cycleType]
    exact card_le_univ _
  have hm : Fintype.card (Letter g) = 2*g+1 := Fintype.card_fin _
  have h : Module.finrank Bit ↥(fixedSpace σ) + 2*(g+1) =
      σ.cycleType.sum + σ.cycleType.card + 2*(Fintype.card (Letter g) - σ.cycleType.sum) := by
    omega
  have hpow (a b : ℕ) : (-1 : ℤˣ)^(a+2*b) = (-1 : ℤˣ)^a := by
    rw [pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one]
  exact (hpow _ (g+1)).symm.trans (by rw [h,hpow])

end Levels.Roots
