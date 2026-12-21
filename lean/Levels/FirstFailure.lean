import Levels.Detection

noncomputable section

open Finset

namespace Levels

variable {G : Type} [AddCommGroup G]

theorem Primary.bound [Finite G] (h : Primary G) :
    ∃ e : ℕ, ∀ x : G, (2^e : ℕ) • x = 0 := by
  classical
  letI := Fintype.ofFinite G
  choose k hk using h
  refine ⟨univ.sup k, fun x => ?_⟩
  have hx : k x ≤ univ.sup k := le_sup (f := k) (mem_univ x)
  obtain ⟨m,hm⟩ := Nat.pow_dvd_pow 2 hx
  rw [hm, mul_comm, mul_smul, hk, smul_zero]

theorem Primary.last [Finite G] (h : Primary G) {x : G} (hx : x ≠ 0) :
    ∃ k, ∀ b, x ∈ layer G b ↔ b ≤ k := by
  classical
  have fail : ∃ b, x ∉ layer G b := by
    obtain ⟨e,he⟩ := h.bound
    exact ⟨e, fun ⟨y,hy⟩ => hx (hy.symm.trans (he y))⟩
  let n := Nat.find fail
  have hn : x ∉ layer G n := Nat.find_spec fail
  have hp : n ≠ 0 := fun he => hn (he.symm ▸ layer_zero x)
  refine ⟨n-1, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · by_contra! bad
    exact hn (layer_anti (by omega : n ≤ b) hb)
  · by_contra hn'
    have : n ≤ b := Nat.find_min' fail hn'
    omega

theorem Site.first_failure {g : ℕ} {D : Site G g} {x : G}
    (h : D.Inputs x) (hg : 2 ≤ g) (hx : x ≠ 0) :
    ∃ k, IsGreatest {b | x ∈ layer G b} k ∧
      IsLeast {b | 1 ≤ b ∧ ¬ D.Survives b} (k+1) := by
  letI := h.finite
  obtain ⟨k,hk⟩ := h.primary.last hx
  refine ⟨k, ⟨(hk k).mpr le_rfl, fun b hb => (hk b).mp hb⟩, ⟨?_,?_⟩, ?_⟩
  · omega
  · rw [Site.full_test h hg, hk]; omega
  · intro b hb
    have hn := hb.2
    rw [Site.full_test h hg, hk] at hn
    omega

end Levels
