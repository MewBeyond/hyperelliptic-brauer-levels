import Levels.Hyperbolic

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {p : Pairing G} {e b : ℕ}

theorem axis_killed (f : Cyc e →+ G) :
    (2^b : ℕ) • (2^(e-b) : ℕ) • f 1 = 0 := by
  have hx : (2^e : ℕ) • f 1 = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_self,map_zero]
  rw [← mul_smul,← pow_add]
  obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 2 (by omega : e ≤ b+(e-b))
  rw [hk,mul_comm,mul_smul,hx,smul_zero]

theorem axis_member (f : Cyc e →+ G) (a : Cyc e)
    (ha : (2^(e-b) : ℕ) • a.val • unitValue (2^e) = 0) :
    f a ∈ layer G b := by
  by_cases hb : e ≤ b
  · rw [Nat.sub_eq_zero_of_le hb,pow_zero,one_smul] at ha
    rw [val_kill a ha,map_zero]
    exact AddSubgroup.zero_mem _
  rw [← mul_smul] at ha
  have hd := addOrderOf_dvd_of_nsmul_eq_zero ha
  rw [unit_order (pow_pos (by decide) _)] at hd
  have ht : 2^e = 2^(e-b)*2^b := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  conv_lhs at hd => rw [ht]
  rw [mul_dvd_mul_iff_left (by positivity : (2^(e-b) : ℕ) ≠ 0)] at hd
  obtain ⟨k,hk⟩ := hd
  rw [cyclic_val,hk,mul_smul]
  exact mem_mult.mpr ⟨_,rfl⟩

theorem test_components {x y : G} {f g : Cyc e →+ G}
    (alt : Alternating p) (hp : p x y = unitValue (2^e)) (hf : f 1 = x) (hg : g 1 = y)
    {a c : Cyc e} {z : ↥(perp p x y)}
    (ht : ∀ u : G, (2^b : ℕ) • u = 0 → p (f a + g c + z.val) u = 0) :
    f a ∈ layer G b ∧ g c ∈ layer G b := by
  have h1 := ht _ (axis_killed (b := b) f)
  have h2 := ht _ (axis_killed (b := b) g)
  obtain ⟨hz,hz'⟩ := mem_perp.mp z.property
  rw [map_nsmul,hf,alt.neg x,cyclic_val f a,cyclic_val g c,hf,hg,
    map_add,map_add,map_nsmul,map_nsmul,alt x,hp,hz,smul_zero,zero_add,add_zero,
    smul_neg,neg_eq_zero] at h1
  rw [map_nsmul,hg,alt.neg y,cyclic_val f a,cyclic_val g c,hf,hg,
    map_add,map_add,map_nsmul,map_nsmul,alt y,alt.neg x y,hp,hz',
    smul_zero,add_zero,add_zero] at h2
  simp only [smul_neg,neg_neg] at h2
  exact ⟨axis_member f a h2,axis_member g c h1⟩

end Levels
