import Levels.Kummer

noncomputable section

open Finset

namespace Levels.Kummer

variable {G : Type} [AddCommGroup G] {K : Kummer G}

theorem Exact.splitting (h : K.Exact) (b : ℕ) :
    Nonempty (((Fin K.rank → Bit) × ↥(slice G b)) ≃ ↥(slice K.S b)) := by
  classical
  let F := {u : K.S // K.π u = 0 ∧ (2 : ℕ) • u = 0}
  obtain ⟨e⟩ := h.basis
  have hl (y : ↥(slice G b)) := h.lift y.property
  choose l hm hd using hl
  let f : F × ↥(slice G b) → ↥(slice K.S b) := fun z =>
    ⟨z.1.val + l z.2,(slice K.S b).add_mem (h.in_layer b z.1) (hm z.2)⟩
  have hf (z : F × ↥(slice G b)) : K.π (f z).val = z.2.val := by
    simp only [f,map_add,z.1.property.1,hd,zero_add]
  have hi : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨c,v⟩ he
    obtain rfl : u = v := Subtype.ext ((hf (a,u)).symm.trans (by rw [he,hf]))
    have hv : a.val + l u = c.val + l u := congrArg Subtype.val he
    rw [show a = c from Subtype.ext (add_right_cancel hv)]
  have hs : Function.Surjective f := by
    intro z
    let y : ↥(slice G b) := ⟨_,K.slice_image z.property⟩
    refine ⟨(⟨z.val-l y,?_,?_⟩,y),Subtype.ext (sub_add_cancel _ _)⟩
    · rw [map_sub,hd]; exact sub_self _
    · rw [smul_sub,(mem_slice.mp z.property).2,(mem_slice.mp (hm y)).2,sub_zero]
  exact ⟨(e.prodCongr (Equiv.refl _)).trans (Equiv.ofBijective f ⟨hi,hs⟩)⟩

/-- Zero-based index b means the image from the level b+1 Selmer group. -/
def ranks (K : Kummer G) (b : ℕ) := Nat.log 2 (Nat.card ↥(K.filtered b))

theorem Exact.rank [Finite G] (h : K.Exact) (b : ℕ) :
    K.ranks b = K.rank + width G b := by
  obtain ⟨e⟩ := h.splitting b
  have he := Nat.card_congr e
  rw [Nat.card_prod,card_slice,cardBit,Module.finrank_pi,Fintype.card_fin,← pow_add] at he
  rw [ranks,filtered_eq,← he,Nat.log_pow (by decide : 1 < 2)]

theorem Exact.rank_infty [Finite G] (h : K.Exact) (p : Primary G) :
    ∃ e, ∀ b ≥ e, K.ranks b = K.rank := by
  obtain ⟨e,he⟩ := p.width_ends
  exact ⟨e,fun b hb => by rw [h.rank, he b hb, Nat.add_zero]⟩

end Levels.Kummer
