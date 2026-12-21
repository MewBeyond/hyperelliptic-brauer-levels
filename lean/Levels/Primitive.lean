import Levels.Rigidity

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G] {p : Pairing G}

theorem Alternating.neg (ha : Alternating p) (x y : G) : p y x = -(p x y) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [map_add,AddMonoidHom.add_apply,ha x,ha y,add_zero,zero_add] using ha (x+y)

theorem normalize_unit {b : ℕ} {z : Values}
    (hn : (2^b : ℕ) • z ≠ 0) (hz : (2^(b+1) : ℕ) • z = 0) :
    ∃ m : ℤ, m • z = unitValue (2^(b+1)) := by
  let d := 2^(b+1)
  have hd : 0 < d := pow_pos (by decide) _
  obtain ⟨i,_,hi⟩ := (value_span hd z).mp hz
  have hu : d • unitValue d = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [unit_order hd])
  have hc : Nat.Coprime i d := by
    refine (Nat.Coprime.pow_left (b+1) (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)).symm
    rintro ⟨k,rfl⟩
    apply hn
    rw [← hi,← mul_smul,← mul_assoc,← pow_succ,mul_comm,mul_smul,hu,smul_zero]
  refine ⟨i.gcdA d,?_⟩
  have h := Nat.gcd_eq_gcd_ab i d
  rw [hc.gcd_eq_one,Nat.cast_one] at h
  calc
    i.gcdA d • z = ((i : ℤ) * i.gcdA d + (d : ℤ) * i.gcdB d) • unitValue d := by
      rw [add_smul,mul_comm (i : ℤ),mul_comm (d : ℤ),mul_smul,mul_smul,
        natCast_zsmul,natCast_zsmul,hu,smul_zero,add_zero,hi]
    _ = unitValue d := by rw [← h,one_smul]

theorem maximal_pair [Finite G] [Nontrivial G] (hp : Primary G) (hs : Separates p) :
    ∃ e : ℕ, 0 < e ∧ (∀ z : G, (2^e : ℕ) • z = 0) ∧
      ∃ x y : G, p x y = unitValue (2^e) := by
  let e := Nat.find hp.bound
  have hb : ∀ z : G, (2^e : ℕ) • z = 0 := Nat.find_spec hp.bound
  have he : 0 < e := by
    obtain ⟨x,hx⟩ := exists_ne (0 : G)
    by_contra! h
    exact hx (by simpa [Nat.eq_zero_of_le_zero h] using hb x)
  have lo : ¬ ∀ z : G, (2^(e-1) : ℕ) • z = 0 :=
    Nat.find_min hp.bound (show e-1 < e by omega)
  obtain ⟨x,hx⟩ := not_forall.mp lo
  obtain ⟨y,hy⟩ := hs _ hx
  rw [map_nsmul, AddMonoidHom.nsmul_apply] at hy
  have he' : e - 1 + 1 = e := by omega
  have hz : (2^(e-1+1) : ℕ) • p x y = 0 := by rw [he',← map_nsmul,hb,map_zero]
  obtain ⟨m,hm⟩ := normalize_unit hy hz
  exact ⟨e,he,hb,x,m • y,by rw [map_zsmul,hm,he']⟩

end Levels
