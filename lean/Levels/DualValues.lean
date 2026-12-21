import Levels.Components

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {p : Pairing G}

theorem Hyperbolic.hidden (h : Hyperbolic p) {b : ℕ} {x : G}
    (ht : ∀ y, (2^b : ℕ) • y = 0 → p x y = 0) : x ∈ layer G b := by
  induction h with
  | @nil U _ _ hz =>
    rw [@Subsingleton.elim U hz x 0]
    exact AddSubgroup.zero_mem _
  | @split U _ _ u v w e f g he alt hp hf hg bij tail ih =>
    obtain ⟨⟨⟨a,c⟩,z⟩,rfl⟩ := bij.2 x
    change ∀ y, (2^b : ℕ) • y = 0 → u (f a + g c + z.val) y = 0 at ht
    have hm : z ∈ layer ↥(perp u v w) b := by
      apply ih
      intro l hl
      have hx := ht l.val (congrArg Subtype.val hl)
      obtain ⟨h1,h2⟩ := mem_perp.mp l.property
      rw [cyclic_val f a,cyclic_val g c,hf,hg,map_add,map_add,map_nsmul,map_nsmul,
        AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.nsmul_apply,
        AddMonoidHom.nsmul_apply,h1,h2,smul_zero,smul_zero,zero_add,zero_add] at hx
      exact hx
    obtain ⟨l,hl⟩ := mem_mult.mp hm
    obtain ⟨h₁,h₂⟩ := test_components alt hp hf hg ht
    exact (layer U b).add_mem ((layer U b).add_mem h₁ h₂)
      (mem_mult.mpr ⟨l.val,congrArg Subtype.val hl⟩)

theorem Hyperbolic.prescribe (h : Hyperbolic p) (x : G) (b : ℕ) :
    ∃ y : G, (2^b : ℕ) • y = 0 ∧ p x y = unitValue (trajectory x b) := by
  have hd : trajectory x b ∣ 2^b := residue_dvd.mpr (mem_mult.mpr ⟨x,rfl⟩)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [hi]
  cases i with
  | zero =>
    have hz := unit_order (by decide : 0 < 1)
    exact ⟨0,smul_zero _,by rw [pow_zero,map_zero,order_one.mp hz]⟩
  | succ i =>
    have hn : ¬ ∀ y, (2^b : ℕ) • y = 0 → p ((2^i : ℕ) • x) y = 0 := by
      intro hb
      have hu : trajectory x b ∣ 2^i := residue_dvd.mpr (h.hidden hb)
      rw [hi,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hu
      omega
    push Not at hn
    obtain ⟨y,hy,hn⟩ := hn
    rw [map_nsmul,AddMonoidHom.nsmul_apply] at hn
    obtain ⟨m,hm⟩ := mem_mult.mp (residue_dvd.mp (dvd_refl (trajectory x b)))
    rw [hi] at hm
    have hz : (2^(i+1) : ℕ) • p x y = 0 := by
      rw [← AddMonoidHom.nsmul_apply,← map_nsmul,← hm,map_nsmul,
        AddMonoidHom.nsmul_apply,← map_nsmul,hy,map_zero]
    obtain ⟨r,hr⟩ := normalize_unit hn hz
    exact ⟨r • y,by rw [smul_comm,hy,smul_zero],by rw [map_zsmul,hr]⟩

end Levels
