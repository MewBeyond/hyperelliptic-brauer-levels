import Levels.Digits
import Levels.ProductMass

noncomputable section

open Finset

namespace Levels.Digits

open Mat Filter Topology

theorem product_total {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hn : 0 ≤ f) (hm : 0 ≤ g) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : α × β => f z.1 * g z.2) (a*b) := by
  apply prod_sum (fun z => mul_nonneg (hn z.1) (hm z.2)) (fun i => (hg.mul_left (f i)).summable)
  simp only [tsum_mul_left,hg.tsum_eq]
  exact hf.mul_right _

theorem box_sum {u : ℝ} (hu : Admissible u) (d : ℕ) :
    HasSum (fun a : Box d => factor u a.val d) (A u d)⁻¹ := by
  induction d generalizing u with
  | zero =>
    let a : Box 0 := ⟨fun _ => 0,fun _ _ => rfl⟩
    have he (i : Box 0) : i = a := Subtype.ext (funext fun j => i.property j (Nat.zero_le _))
    rw [Azero,inv_one,show (1:ℝ) = factor u a.val 0 by simp [factor]]
    exact hasSum_single a fun i h => (h (he i)).elim
  | succ d ih =>
    rw [← (splitBox d).hasSum_iff,Astart,mul_inv]
    have ht := product_total (f := fun n : ℕ => u^n)
      (g := fun a : Box d => factor (u*Q) a.val d)
      (fun _ => pow_nonneg hu.1 _) (fun _ => factor_nn hu.shift.1 _ _)
      (hasSum_geometric_of_lt_one hu.1 hu.lt) (ih hu.shift)
    convert ht using 1
    funext z
    exact factor_step _ _ _ _

def embed (d : ℕ) (a : Box d) : Space := ⟨a.val,d,a.property⟩

theorem to_space (d : ℕ) : Function.Injective (embed d) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : Space => a.val) h)

theorem weight_sum {u : ℝ} (hu : Admissible u) (d : ℕ) :
    HasSum (fun a => weight u (embed d a)) (A u d)⁻¹ := by
  convert box_sum hu d using 1
  funext a
  exact weight_eq u (embed d a) (d := d) a.property

theorem controlled {u : ℝ} (hu : Admissible u) (d : ℕ) :
    HasSum (fun a : Space => pay (Ends a.val d) (weight u a)) (A u d)⁻¹ := by
  refine (Function.Injective.hasSum_iff (to_space d) ?_).mp ?_
  · intro i hi
    exact pay_no (fun h => hi ⟨⟨i.val,h⟩,rfl⟩) _
  · convert weight_sum hu d using 1
    funext z
    exact pay_yes (show Ends (embed d z).val d from z.property) _

end Levels.Digits
