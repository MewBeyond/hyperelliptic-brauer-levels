import Levels.Primitive

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {p : Pairing G} {x y : G} {e : ℕ}

def perp (p : Pairing G) (x y : G) : AddSubgroup G :=
  (p x).ker ⊓ (p y).ker

theorem mem_perp {z : G} : z ∈ perp p x y ↔ p x z = 0 ∧ p y z = 0 := Iff.rfl

def combine (p : Pairing G) (x y : G) (f g : Cyc e →+ G) :
    (Cyc e × Cyc e) × ↥(perp p x y) →+ G :=
  AddMonoidHom.mk' (fun a => f a.1.1 + g a.1.2 + a.2.val) fun a b => by
    simp only [Prod.fst_add,Prod.snd_add,AddSubgroup.coe_add,map_add]
    abel

theorem cyclic_val (f : Cyc e →+ G) (a : Cyc e) : f a = a.val • f 1 := by
  rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem val_kill (a : Cyc e) (ha : a.val • unitValue (2^e) = 0) : a = 0 := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero ha
  rw [unit_order (pow_pos (by decide) _)] at hd
  exact (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt hd a.val_lt)

variable {f g : Cyc e →+ G} (ha : Alternating p)
  (hp : p x y = unitValue (2^e)) (hf : f 1 = x) (hg : g 1 = y)
include ha hp hf hg

theorem combine_zero {a : (Cyc e × Cyc e) × ↥(perp p x y)}
    (h : combine p x y f g a = 0) : a = 0 := by
  rcases a with ⟨⟨u,v⟩,z⟩
  have h0 : f u + g v + z.val = 0 := h
  have he := congrArg (p x) h0
  have he' := congrArg (p y) h0
  obtain ⟨hz,hz'⟩ := mem_perp.mp z.property
  rw [cyclic_val f u,cyclic_val g v,hf,hg,map_add,map_add,map_nsmul,map_nsmul,
    ha x,hp,hz,smul_zero,zero_add,add_zero,map_zero] at he
  rw [cyclic_val f u,cyclic_val g v,hf,hg,map_add,map_add,map_nsmul,map_nsmul,
    ha y,ha.neg x y,hp,hz',smul_zero,add_zero,add_zero,map_zero,smul_neg,
    neg_eq_zero] at he'
  have hv := val_kill _ he
  have hu := val_kill _ he'
  rw [hu,hv,map_zero,map_zero,zero_add,zero_add] at h0
  have hz0 : z = 0 := Subtype.ext h0
  rw [hu,hv,hz0]
  rfl

theorem combine_onto (hb : ∀ z : G, (2^e : ℕ) • z = 0) :
    Function.Surjective (combine p x y f g) := by
  intro z
  have hn : 0 < 2^e := pow_pos (by decide) _
  obtain ⟨u,_,hu⟩ := (value_span hn (-(p y z))).mp
    (by rw [smul_neg,← map_nsmul,hb,map_zero,neg_zero])
  obtain ⟨v,_,hv⟩ := (value_span hn (p x z)).mp (by rw [← map_nsmul,hb,map_zero])
  let a := u • (1 : Cyc e)
  let b := v • (1 : Cyc e)
  have hz : z - (f a + g b) ∈ perp p x y := by
    apply mem_perp.mpr
    dsimp [a,b]
    rw [map_nsmul,map_nsmul,hf,hg]
    constructor
    · rw [map_sub,map_add,map_nsmul,map_nsmul,ha x,hp,hv,smul_zero,zero_add,sub_self]
    · rw [map_sub,map_add,map_nsmul,map_nsmul,ha y,ha.neg x y,hp,smul_neg,hu,
        neg_neg,smul_zero,add_zero,sub_self]
  refine ⟨((a,b),⟨_,hz⟩),?_⟩
  exact add_sub_cancel _ _

end Levels
