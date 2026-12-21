import Levels.Marked

noncomputable section

open Finset

namespace Levels

variable {G : Type} [AddCommGroup G] [Finite G]

def Separates (p : Pairing G) : Prop := ∀ x ≠ 0, ∃ y, p x y ≠ 0

omit [Finite G] in
theorem highest_nonzero (hp : Primary G) {b : ℕ} {x : G} (hx : (2^b : ℕ) • x ≠ 0) :
    ∃ i ≥ b, (2^i : ℕ) • x ≠ 0 ∧ (2^(i+1) : ℕ) • x = 0 := by
  classical
  let a := Nat.find (hp x)
  have ha : (2^a : ℕ) • x = 0 := Nat.find_spec (hp x)
  have hb : b < a := by
    by_contra! h
    obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 2 h
    apply hx
    rw [hz,mul_comm,mul_smul,ha,smul_zero]
  refine ⟨a-1,by omega, ?_,?_⟩
  · exact Nat.find_min (hp x) (by change a-1 < a; omega)
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]

theorem width_large {b : ℕ} {x y : G} (hx : x ∈ slice G b) (hy : y ∈ slice G b)
    (hnx : x ≠ 0) (hny : y ≠ 0) (hxy : x ≠ y) : 2 ≤ width G b := by
  classical
  letI := Fintype.ofFinite ↥(slice G b)
  let u : ↥(slice G b) := ⟨x,hx⟩
  let v : ↥(slice G b) := ⟨y,hy⟩
  have hu : u ≠ 0 := fun h => hnx (congrArg Subtype.val h)
  have hv : v ≠ 0 := fun h => hny (congrArg Subtype.val h)
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
  have h3 : 3 ≤ Nat.card ↥(slice G b) := by
    rw [Nat.card_eq_fintype_card]
    simpa [hu,hv,huv] using card_le_univ ({u,v,0} : Finset ↥(slice G b))
  rw [card_slice] at h3
  by_contra! h
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : width G b ≤ 1)
  omega

theorem paired_width (hp : Primary G) {p : Pairing G} (ha : Alternating p)
    (hs : Separates p) {b : ℕ} (hb : 0 < width G b) : 2 ≤ width G b := by
  have hn : ¬ ∀ x ∈ slice G b, x = (0 : G) := mt width_eq_zero.mpr hb.ne'
  push Not at hn
  obtain ⟨x,hx,h0⟩ := hn
  obtain ⟨z,hnz⟩ := hs x h0
  have hnb : (2^b : ℕ) • z ≠ 0 := by
    intro he
    obtain ⟨u,hu⟩ := mem_mult.mp (mem_slice.mp hx).1
    apply hnz
    rw [← hu,map_nsmul,AddMonoidHom.nsmul_apply,← map_nsmul,he,map_zero]
  obtain ⟨i,hi,hn',he⟩ := highest_nonzero hp hnb
  apply width_large hx (y := (2^i : ℕ) • z) _ h0 hn'
  · intro eq
    apply hnz
    rw [eq,map_nsmul,AddMonoidHom.nsmul_apply,ha,smul_zero]
  · exact mem_slice.mpr ⟨layer_anti hi (mem_mult.mpr ⟨z,rfl⟩),by rwa [← mul_smul,← pow_succ']⟩

end Levels
