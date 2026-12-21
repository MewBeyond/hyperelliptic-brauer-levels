import Levels.EntranceTotal
import Levels.Entrance

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem q_shift (s j : ℕ) : q (s+2*j) = q s * blockWeight (t s) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,qnext,ih,block_succ]
    have h : t (s+2*j) = t s * Q^(2*j) := by
      rw [t,t,← xpow_two,← pow_add]
      ring
    rw [h,mul_assoc]

theorem block_add (u : ℝ) (k d : ℕ) :
    blockWeight u (k+d) = blockWeight u k * blockWeight (u*Q^(2*k)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,block_succ,block_succ _ d,ih,Nat.mul_add,pow_add]
    ring

theorem parity_init {e : ℕ} (he : e ≤ 1) :
    q e = 1 ∧ entrance e = aInf (t e) := by
  have hm : A x e = gprod e := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [Astep x 0,gstep 0]; simp
  have hq : q e = 1 := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;> simp
  rw [entrance_split,mainC,hq,hm,one_mul,div_self (gpos _).ne',one_mul]
  exact ⟨rfl,rfl⟩

theorem entrance_expr {e : ℕ} (he : e ≤ 1) (j : ℕ) :
    entrance (e+2*j) = aInf (t e) * blockWeight (t e) j / (D j * A (t e) j) := by
  rw [← (parity_init he).2,entrance,entrance,gsplit e he,q_shift]
  ring

theorem transition {e : ℕ} (he : e ≤ 1) (d j : ℕ) :
    law (e+2*d) (e+2*j) = state (t e) d j := by
  by_cases h : j ≤ d
  · rw [show e+2*d = e+2*j+2*(d-j) by omega,kernel,entry,
      show e+2*j+2*(d-j) = e+2*d by omega,q_shift,(parity_init he).1,
      gsplit e he,gsplit e he,state,term,gaussian,if_pos h]
    have hg := gpos e
    have h1 := Dpos j
    have h2 := Dpos (d-j)
    have h3 := Apos (tlt e) j
    field_simp
  · rw [out (by omega : e+2*d < e+2*j),state_out (by omega : d < j)]

theorem first_limit (e j : ℕ) :
    Tendsto (fun d => law (2*d+e) (e+2*j)) atTop (𝓝 (entrance (e+2*j))) := by
  have hj : Tendsto (fun n : ℕ => n-j) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop (k+j)).mono fun m hm => by omega
  refine ((entry_limit (e+2*j)).comp hj).congr' ?_
  filter_upwards [eventually_ge_atTop j] with d hd
  simp only [Function.comp_apply]
  rw [show e+2*j+2*(d-j) = 2*d+e by omega]

end Levels.Path
