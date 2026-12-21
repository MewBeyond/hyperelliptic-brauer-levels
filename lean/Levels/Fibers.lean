import Levels.Counts

noncomputable section

open Finset

namespace Levels

variable {G : Type} [AddCommGroup G]

def countAt (i : ℕ) (P : G → Prop) : ℕ :=
  number (fun x => x ∈ layer G i ∧ P x)

theorem countAt_eq {P Q : G → Prop} (i : ℕ)
    (h : ∀ x ∈ layer G i, P x ↔ Q x) : countAt i P = countAt i Q := by
  apply number_congr
  intro x
  exact and_congr_right (h x)

theorem countAt_zero (P : G → Prop) : countAt 0 P = number P :=
  number_congr (fun x => and_iff_right (layer_zero x))

theorem countAt_split [Finite G] (P : G → Prop) (i : ℕ) :
    countAt i P = countAt (i+1) P +
      number (fun x => (x ∈ layer G i ∧ x ∉ layer G (i+1)) ∧ P x) := by
  unfold countAt
  rw [number_part _ (fun x => x ∈ layer G (i+1))]
  congr 1
  · apply number_congr
    intro x
    exact ⟨fun ⟨⟨_,hp⟩,hn⟩ => ⟨hn,hp⟩,
      fun ⟨hn,hp⟩ => ⟨⟨layer_anti (Nat.le_succ i) hn,hp⟩,hn⟩⟩
  · apply number_congr
    intro x
    exact and_right_comm

theorem double_count [Finite G] (P : G → Prop) (i : ℕ) :
    countAt i (fun x => P ((2 : ℕ) • x)) = 2 ^ width G i * countAt (i+1) P := by
  classical
  let Y := {y : G // y ∈ layer G (i+1) ∧ P y}
  let X := {x : G // x ∈ layer G i ∧ P ((2 : ℕ) • x)}
  have onto (y : Y) := step_onto y.property.1
  choose lift hm hd using onto
  let f : ↥(slice G i) × Y → X := fun z =>
    ⟨z.1.val + lift z.2, (layer G i).add_mem z.1.property.1 (hm z.2), by
      rw [smul_add, (mem_slice.mp z.1.property).2, zero_add, hd]
      exact z.2.property.2⟩
  have hf (z : ↥(slice G i) × Y) : (2 : ℕ) • (f z).val = z.2.val := by
    simp only [f, smul_add, (mem_slice.mp z.1.property).2, zero_add, hd]
  have hi : Function.Injective f := by
    rintro ⟨u,y⟩ ⟨v,z⟩ he
    have ey : y = z := Subtype.ext ((hf (u,y)).symm.trans (by rw [he,hf]))
    subst z
    have h : u.val + lift y = v.val + lift y := congrArg Subtype.val he
    rw [show u = v from Subtype.ext (add_right_cancel h)]
  have hs : Function.Surjective f := by
    intro x
    let y : Y := ⟨_, layer_step x.property.1, x.property.2⟩
    refine ⟨(⟨x.val - lift y, mem_slice.mpr ⟨(layer G i).sub_mem x.property.1 (hm y),?_⟩⟩,y),?_⟩
    · rw [smul_sub, hd]; exact sub_self _
    · exact Subtype.ext (sub_add_cancel _ _)
  have hh := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Nat.card_prod, card_slice] at hh
  exact hh.symm

end Levels
