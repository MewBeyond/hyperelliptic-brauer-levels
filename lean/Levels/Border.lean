import Levels.MatrixSpace

noncomputable section

open Finset

namespace Levels.Mat

variable {n : ℕ}

def head (x : Space (n+1)) := x 0
def rest (x : Space (n+1)) : Space n := fun i => x i.succ
def join (a : Bit) (x : Space n) : Space (n+1) :=
  Fin.cons (α := fun _ => Bit) a x

@[simp] theorem head_join (a : Bit) (x : Space n) : head (join a x) = a := rfl
@[simp] theorem rest_join (a : Bit) (x : Space n) : rest (join a x) = x := by
  funext i; simp [rest,join]

@[simp] theorem join_parts (x : Space (n+1)) : join (head x) (rest x) = x := by
  funext i; cases i using Fin.cases <;> simp [rest,head,join]

theorem parts (x : Space (n+1)) :
    x = join 0 (rest x) + head x • join (n := n) 1 0 := by
  funext i
  cases i using Fin.cases <;> simp [rest,head,join]

def injectOld (n : ℕ) : Space n →ₗ[Bit] Space (n+1) where
  toFun := join 0
  map_add' := by
    intro x y; funext i; cases i using Fin.cases <;> simp [join]
  map_smul' := by
    intro x y; funext i; cases i using Fin.cases <;> simp [join]

def border (A : Form n) (f : Row n) : Form (n+1) :=
  let r : Space (n+1) →ₗ[Bit] Space n := ⟨⟨rest,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let h : Space (n+1) →ₗ[Bit] Bit := ⟨⟨head,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  ⟨LinearMap.mk₂ Bit (fun x y => A.val (r x) (r y) + h x * f (r y) + h y * f (r x))
    (by intros; simp [add_mul,mul_add]; ring)
    (by intros; simp; ring)
    (by intros; simp [add_mul,mul_add]; ring)
    (by intros; simp; ring), by
      intro x
      rw [LinearMap.mk₂_apply,A.property,zero_add,bitPair]⟩

theorem border_apply (A : Form n) (f : Row n) (x y : Space (n+1)) :
    (border A f).val x y = A.val (rest x) (rest y) +
      head x * f (rest y) + head y * f (rest x) := rfl

theorem border_pair (A : Form n) (f : Row n) (x y : Space n) (a b : Bit) :
    (border A f).val (join a x) (join b y) = A.val x y + a*f y + b*f x := by
  rw [border_apply,rest_join,rest_join,head_join,head_join]

end Levels.Mat
