import Levels.SeriesSum
import Levels.Entrance

noncomputable section

open Finset

namespace Levels.Digits

open Mat Filter Topology

def geom (s : ℕ) : Mass ℕ where
  w k := (1-t s)*t s^k
  nn _ := mul_nonneg (sub_nonneg.mpr (tlt _).le) (pow_pos (tpos _) _).le
  total := by
    have ht := (hasSum_geometric_of_lt_one (tpos s).le (tlt s)).mul_left (1-t s)
    rwa [mul_inv_cancel₀ (sub_pos.mpr (tlt s)).ne'] at ht

theorem series_step (s : ℕ) (z : ℕ × Space) :
    (series s).w (split z) = ((geom s).prod (series (s+1))).w z := by
  rcases z with ⟨j,a⟩
  simp only [series,Mass.prod,geom,weight_step,shift_inf s,tnext s]
  ring

theorem segment_step (s d : ℕ) (z : ℕ × Box d) :
    (segment s (d+1)).w (splitBox d z) = ((geom s).prod (segment (s+1) d)).w z := by
  rcases z with ⟨j,a⟩
  simp only [segment,Mass.prod,geom,splitBox,Equiv.coe_fn_mk,factor_step,Astart,tnext s]
  ring

theorem transform {α β : Type} (μ : Mass α) (ν : Mass β) (e : β ≃ α)
    (hw : ∀ z, μ.w (e z) = ν.w z) (P : α → Prop) :
    μ.prob P = ν.prob (fun z => P (e z)) := by
  rw [Mass.prob,← e.tsum_eq]
  simp only [hw,Mass.prob]

def cylinder (d : ℕ) (P : ℕ → ℕ → Prop) (a : ℕ → ℕ) := ∀ i < d, P i (a i)
theorem cylinder_step (d : ℕ) (P : ℕ → ℕ → Prop) (n : ℕ) (a : ℕ → ℕ) :
    cylinder (d+1) P (appendOne n a) ↔
      P 0 n ∧ cylinder d (fun i => P (i+1)) a := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos _),fun i hi => h _ (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h₀,h⟩ (_|i) hi
    · exact h₀
    · exact h i (Nat.lt_of_succ_lt_succ hi)

theorem series_independent (s d : ℕ) (P : ℕ → ℕ → Prop) :
    (series s).prob (fun a => cylinder d P a.val) =
      ∏ i ∈ range d, (geom (s+i)).prob (P i) := by
  induction d generalizing s P with
  | zero => simp [cylinder,Mass.all]
  | succ d ih =>
    rw [transform _ _ split (series_step s),prod_range_succ',Nat.add_zero,mul_comm]
    have hx := ((geom s).rectangle (series (s+1)) (P 0)
      (fun a => cylinder d (fun i => P (i+1)) a.val))
    refine Eq.trans (b := ((geom s).prod (series (s+1))).prob
        (fun z => P 0 z.1 ∧ cylinder d (fun i => P (i+1)) z.2.val)) ?_ ?_
    · exact Mass.congr _ fun _ _ => cylinder_step _ _ _ _
    · rw [hx,ih]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show s+1+i=s+(i+1) by omega]

theorem segment_independent (s d : ℕ) (P : ℕ → ℕ → Prop) :
    (segment s d).prob (fun a => cylinder d P a.val) =
      ∏ i ∈ range d, (geom (s+i)).prob (P i) := by
  induction d generalizing s P with
  | zero => simp [cylinder,Mass.all]
  | succ d ih =>
    rw [transform _ _ (splitBox d) (segment_step s d),prod_range_succ',Nat.add_zero,mul_comm]
    have hx := ((geom s).rectangle (segment (s+1) d) (P 0)
      (fun a => cylinder d (fun i => P (i+1)) a.val))
    refine Eq.trans (b := ((geom s).prod (segment (s+1) d)).prob
        (fun z => P 0 z.1 ∧ cylinder d (fun i => P (i+1)) z.2.val)) ?_ ?_
    · exact Mass.congr _ fun _ _ => cylinder_step _ _ _ _
    · rw [hx,ih]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show s+1+i=s+(i+1) by omega]

end Levels.Digits
