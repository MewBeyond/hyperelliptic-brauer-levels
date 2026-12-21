import Levels.Plane

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {p : Pairing G} {x y : G} {e : ℕ}

def restrictPair (p : Pairing G) (U : AddSubgroup G) : Pairing ↥U :=
  AddMonoidHom.mk' (fun z : ↥U => (p z.val).comp U.subtype)
    fun z w => by
      ext u
      exact congrArg (fun t : G →+ Values => t u.val) (map_add p z.val w.val)

theorem restrict_alt (ha : Alternating p) (U : AddSubgroup G) :
    Alternating (restrictPair p U) := fun z => ha z.val

theorem restrict_primary (hp : Primary G) (U : AddSubgroup G) : Primary ↥U := by
  intro z
  obtain ⟨k,hk⟩ := hp z.val
  exact ⟨k,Subtype.ext hk⟩

variable {f g : Cyc e →+ G}

theorem restrict_separates (ha : Alternating p) (hs : Separates p)
    (hf : f 1 = x) (hg : g 1 = y) (hr : Function.Surjective (combine p x y f g)) :
    Separates (restrictPair p (perp p x y)) := by
  intro z hn
  obtain ⟨u,hu⟩ := hs z.val (fun hz => hn (Subtype.ext hz))
  obtain ⟨⟨⟨a,b⟩,v⟩,rfl⟩ := hr u
  obtain ⟨h1,h2⟩ := mem_perp.mp z.property
  change p z.val (f a + g b + v.val) ≠ 0 at hu
  rw [cyclic_val f a,cyclic_val g b,hf,hg,map_add,map_add,map_nsmul,map_nsmul,
    ha.neg x z.val,ha.neg y z.val,h1,h2,neg_zero,smul_zero,smul_zero,zero_add,zero_add] at hu
  exact ⟨v,hu⟩

theorem combine_bijective (ha : Alternating p)
    (hp : p x y = unitValue (2^e)) (hf : f 1 = x) (hg : g 1 = y)
    (hb : ∀ z : G, (2^e : ℕ) • z = 0) :
    Function.Bijective (combine p x y f g) := by
  refine ⟨?_,combine_onto ha hp hf hg hb⟩
  intro a b h
  exact sub_eq_zero.mp (combine_zero ha hp hf hg (a := a-b) (by
    rw [map_sub,h,sub_self]))

theorem perp_smaller [Finite G] (he : 0 < e) (h : Function.Bijective (combine p x y f g)) :
    Nat.card ↥(perp p x y) < Nat.card G := by
  have hc := Nat.card_congr (AddEquiv.ofBijective _ h).toEquiv
  rw [Nat.card_prod,Nat.card_prod,Nat.card_zmod] at hc
  have ht : 1 < 2^e := one_lt_pow₀ (by decide) he.ne'
  rw [← hc]
  have h2 : 1 < 2^e * 2^e := by nlinarith
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right h2 (Nat.card_pos (α := ↥(perp p x y)))

end Levels
