import Levels.Reconstruct

noncomputable section

open Finset

namespace Levels

open scoped Classical

theorem sum_total {w : Trace} {d : ℕ} (hd : Ends w d) :
    ∑ i ∈ range d, w i = massLog w := by
  have hw : ∃ i, Ends w i := ⟨d,hd⟩
  have hs (k : ℕ) (hk : Ends w k) (hm : k ≤ max d (cutoff w)) :
      ∑ i ∈ range k, w i = ∑ i ∈ range (max d (cutoff w)), w i := by
    apply sum_subset (range_mono hm)
    exact fun i _ hi => hk i (Nat.ge_of_not_lt (mt mem_range.mpr hi))
  simp only [massLog,block,zero_add]
  rw [hs d hd (le_max_left _ _),hs _ (cutoff_spec hw) (le_max_right _ _)]

theorem rigidity {u w : Trace} (hu : ∃ d, Ends u d) (hw : ∃ d, Ends w d)
    (hle : u ≤ w) (he : massLog u = massLog w) : u = w := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hw
  funext i
  apply le_antisymm (hle i)
  by_contra! hlt
  let d := max (max a b) (i+1)
  have hh : ∑ j ∈ range d, u j < ∑ j ∈ range d, w j :=
    sum_lt_sum (fun j _ => hle j) ⟨i,mem_range.mpr (by unfold d; omega),hlt⟩
  have hd : Ends u d := fun j h => ha j (by unfold d at h; omega)
  have hk : Ends w d := fun j h => hb j (by unfold d at h; omega)
  rw [sum_total hd,sum_total hk,he] at hh
  exact lt_irrefl _ hh

variable {G U : Type} [AddCommGroup G] [AddCommGroup U]

theorem equiv_slice (f : G ≃+ U) (x : G) (b : ℕ) : f x ∈ slice U b ↔ x ∈ slice G b := by
  rw [mem_slice,mem_slice,← map_nsmul,map_eq_zero_iff _ f.injective]
  apply and_congr_left
  intro _
  rw [mem_mult,mem_mult]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨f.symm y,by rw [← map_nsmul,hy,f.symm_apply_apply]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨f y,(map_nsmul f _ _).symm⟩

theorem width_iso [Finite G] [Finite U] (f : G ≃+ U) : width G = width U := by
  funext b
  have he := f.toEquiv.subtypeEquiv (p := fun x => x ∈ slice G b)
    (q := fun x => x ∈ slice U b) fun x => (equiv_slice f x b).symm
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  dsimp only
  rw [← card_slice,← card_slice]
  exact Nat.card_congr he

theorem iso_criterion [Finite G] [Finite U] (p : Primary G) (r : Primary U) :
    Nonempty (G ≃+ U) ↔ width G = width U :=
  ⟨fun ⟨f⟩ => width_iso f,p.iso_of_width r⟩

end Levels
