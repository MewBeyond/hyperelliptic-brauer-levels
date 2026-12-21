import Levels.Border

noncomputable section

open Finset

namespace Levels.Mat

variable {n : ℕ}

def restrictOld (B : Form (n+1)) : Form n :=
  ⟨LinearMap.mk₂ Bit (fun x y => B.val (injectOld n x) (injectOld n y))
    (by intros; simp) (by intros; simp) (by intros; simp)
    (by intros; simp), fun x => B.property _⟩

def extra (B : Form (n+1)) : Row n :=
  (B.val (join 1 0)).comp (injectOld n)

theorem peel (A : Form n) (f : Row n) :
    (restrictOld (border A f), extra (border A f)) = (A,f) := by
  apply Prod.ext
  · apply Subtype.ext
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change (border A f).val (join 0 x) (join 0 y) = A.val x y
    simp [border_pair]
  · refine LinearMap.ext fun y => ?_
    change (border A f).val (join 1 0) (join 0 y) = f y
    simp [border_pair]

theorem rejoin (B : Form (n+1)) : border (restrictOld B) (extra B) = B := by
  apply Subtype.ext
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [border_apply]
  let e := join (n := n) 1 0
  change B.val (join 0 (rest x)) (join 0 (rest y)) +
    head x * B.val e (join 0 (rest y)) + head y * B.val e (join 0 (rest x)) = B.val x y
  conv_rhs => rw [parts x,parts y]
  generalize join 0 (rest x) = u
  generalize join 0 (rest y) = v
  change _ = B.val (u + head x • e) (v + head y • e)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,B.property e,mul_zero,add_zero]
  rw [Alt.flip B.property u e]

def borderEquiv (n : ℕ) : Form n × Row n ≃ Form (n+1) where
  toFun z := border z.1 z.2
  invFun B := (restrictOld B,extra B)
  left_inv z := peel z.1 z.2
  right_inv B := rejoin B

theorem forms_succ (n : ℕ) :
    Nat.card (Form (n+1)) = Nat.card (Form n) * Nat.card (Row n) := by
  rw [← Nat.card_congr (borderEquiv n),Nat.card_prod]

end Levels.Mat
