import Levels.Border

noncomputable section

open Finset

namespace Levels.Mat

variable {n : ℕ} {A : Form n} {f : Row n} {x : Space (n+1)}

theorem mem_border :
    x ∈ rad (border A f) ↔ f (rest x) = 0 ∧ A.val (rest x) = head x • f := by
  rw [rad,LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · have he := LinearMap.congr_fun h (join 1 0)
      simpa [border_apply] using he
    · refine LinearMap.ext fun y => ?_
      apply bitSame
      have he := LinearMap.congr_fun h (join 0 y)
      simpa [border_apply] using he
  · rintro ⟨hf,h⟩
    refine LinearMap.ext fun y => ?_
    rw [border_apply,hf,mul_zero,add_zero,h]
    simp

theorem rad_self (A : Form n) (x y : Space n) (hx : x ∈ rad A) : A.val y x = 0 := by
  rw [Alt.flip A.property, LinearMap.mem_ker.mp hx]
  rfl

end Levels.Mat
