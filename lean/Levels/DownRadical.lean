import Levels.RadicalTest

noncomputable section

open Finset

namespace Levels.Mat

variable {n : ℕ} {A : Form n} {f : Row n} {u : Space n}

theorem head_zero (hf : f ∉ LinearMap.range A.val)
    (z : ↥(rad (border A f))) : head z.val = 0 := by
  by_contra hn
  have h1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hn
  apply hf
  exact ⟨_,by rw [(mem_border.mp z.property).2,h1,one_smul]⟩

def downEquiv (hf : f ∉ LinearMap.range A.val) (hu : u ∈ rad A) (h1 : f u = 1) :
    Bit × ↥(rad (border A f)) ≃ ↥(rad A) where
  toFun z := ⟨rest z.2.val + z.1 • u, (rad A).add_mem (by
    rw [rad,LinearMap.mem_ker,(mem_border.mp z.2.property).2,head_zero hf z.2,zero_smul])
      ((rad A).smul_mem _ hu)⟩
  invFun x := (f x.val, ⟨join 0 (x.val + f x.val • u), by
    rw [mem_border,head_join,rest_join]
    constructor
    · rw [map_add,map_smul,h1,smul_eq_mul,mul_one,bitPair]
    · rw [zero_smul]
      exact LinearMap.mem_ker.mp ((rad A).add_mem x.property ((rad A).smul_mem _ hu))⟩)
  left_inv z := by
    have he : f (rest z.2.val + z.1 • u) = z.1 := by
      rw [map_add,(mem_border.mp z.2.property).1,map_smul,h1,smul_eq_mul,mul_one,zero_add]
    refine Prod.ext he (Subtype.ext ?_)
    change join 0 (rest z.2.val + z.1 • u + f (rest z.2.val + z.1 • u) • u) = z.2.val
    rw [he,add_assoc,binaryModulePair,add_zero,← head_zero hf z.2,join_parts]
  right_inv x := by
    apply Subtype.ext
    change rest (join 0 (x.val + f x.val • u)) + f x.val • u = x.val
    rw [rest_join,add_assoc,binaryModulePair,add_zero]

theorem down (hf : f ∉ LinearMap.range A.val) :
    nullity (border A f) + 1 = nullity A := by
  obtain ⟨x,hx,h1⟩ := exists_one hf
  have he := Nat.card_congr (downEquiv hf hx h1)
  rw [Nat.card_prod,Nat.card_zmod,count_rad,count_rad,← pow_succ'] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

end Levels.Mat
