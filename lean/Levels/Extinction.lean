import Levels.Fibers

noncomputable section

open Finset

namespace Levels

def Ends (w : ℕ → ℕ) (e : ℕ) := ∀ i ≥ e, w i = 0

open scoped Classical

def cutoff (w : ℕ → ℕ) : ℕ :=
  if h : ∃ i, Ends w i then Nat.find h else 0

theorem cutoff_spec {w : ℕ → ℕ} (hw : ∃ i, Ends w i) : Ends w (cutoff w) := by
  rw [cutoff, dif_pos hw]
  exact Nat.find_spec hw

variable {G : Type} [AddCommGroup G] [Finite G] {b : ℕ}

theorem width_eq_zero : width G b = 0 ↔ ∀ x ∈ slice G b, x = (0 : G) := by
  rw [← Nat.pow_right_inj (a := 2) (by decide), pow_zero, ← card_slice,
    Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs,_⟩ x hx
    exact congrArg Subtype.val (hs.elim (⟨x,hx⟩ : ↥(slice G b)) 0)
  · intro h
    refine ⟨⟨fun x y => ?_⟩,⟨0⟩⟩
    exact Subtype.ext ((h x.val x.property).trans (h y.val y.property).symm)

theorem Primary.layer_trivial (p : Primary G) (hw : width G b = 0)
    {x : G} (hx : x ∈ layer G b) : x = 0 := by
  obtain ⟨e,he⟩ := p x
  induction e generalizing x with
  | zero => simpa using he
  | succ e ih =>
    refine width_eq_zero.mp hw x (mem_slice.mpr ⟨hx,ih ((layer G b).nsmul_mem hx 2) ?_⟩)
    rwa [← mul_smul, ← pow_succ]

theorem Primary.width_ends (p : Primary G) : ∃ e, Ends (width G) e := by
  obtain ⟨e,he⟩ := p.bound
  refine ⟨e, fun i hi => width_eq_zero.mpr (fun x hx => ?_)⟩
  obtain ⟨y,hy⟩ := mem_mult.mp (layer_anti hi (mem_slice.mp hx).1)
  exact hy.symm.trans (he y)

theorem Primary.cut (p : Primary G) : Ends (width G) (cutoff (width G)) :=
  cutoff_spec p.width_ends

theorem Primary.count_end (p : Primary G) {i : ℕ} (hi : width G i = 0)
    (P : G → Prop) : countAt i P = if P 0 then 1 else 0 := by
  rw [← number_single (P 0) (0 : G)]
  apply number_congr
  intro x
  constructor
  · rintro ⟨hx,hp⟩
    obtain rfl := p.layer_trivial hi hx
    exact ⟨rfl,hp⟩
  · rintro ⟨rfl,hp⟩
    exact ⟨AddSubgroup.zero_mem _,hp⟩

end Levels
