import Levels.RadicalTest

noncomputable section

open Finset

namespace Levels.Mat

variable {n : ℕ}

def upEquiv (A : Form n) (v : Space n) :
    Bit × ↥(rad A) ≃ ↥(rad (border A (A.val v))) where
  toFun z := ⟨join z.1 (z.2.val + z.1 • v), by
    rw [mem_border,rest_join,head_join]
    constructor
    · rw [map_add,rad_self A _ _ z.2.property,map_smul,A.property,smul_zero,add_zero]
    · rw [map_add,LinearMap.mem_ker.mp z.2.property,map_smul,zero_add]⟩
  invFun x := (head x.val,⟨rest x.val + head x.val • v,by
    rw [rad,LinearMap.mem_ker,map_add,(mem_border.mp x.property).2,
      map_smul,binaryModulePair]⟩)
  left_inv z := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change rest (join _ _) + head (join _ _) • v = z.2.val
    rw [rest_join,head_join,add_assoc,binaryModulePair,add_zero]
  right_inv x := by
    apply Subtype.ext
    change join (head x.val) (rest x.val + head x.val • v + head x.val • v) = x.val
    rw [add_assoc,binaryModulePair,add_zero,join_parts]

theorem up {A : Form n} {f : Row n} (hf : f ∈ LinearMap.range A.val) :
    nullity (border A f) = nullity A + 1 := by
  obtain ⟨v,rfl⟩ := hf
  have he := Nat.card_congr (upEquiv A v)
  rw [Nat.card_prod,Nat.card_zmod,count_rad,count_rad,← pow_succ'] at he
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) he).symm

end Levels.Mat
