import Levels.Limits
import Levels.RadicalBound

noncomputable section

open Finset

namespace Levels.Mat

open Filter Topology

def entrance (j : ℕ) := q j * aInf x / gprod j
def mainC (s : ℕ) := q s * A x s / gprod s

theorem xvalid : Admissible x := ⟨xpos.le,le_rfl⟩

theorem gsplit (e : ℕ) (he : e ≤ 1) (d : ℕ) :
    gprod (e+2*d) = gprod e * D d * A (t e) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show e+2*(d+1) = e+2*d+1+1 by omega,gstep,gstep (e+2*d),ih,Dstep,Astep]
    have ha : x^(2*d+2) = Q^(d+1) := by rw [← Nat.mul_succ,xpow_two]
    have ht : t e * Q^d = x^(2*e+1+2*d) := by rw [t,← xpow_two,← pow_add]
    rw [ht]
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
    · rw [show 0+2*d+1 = 2*0+1+2*d by omega,
          show 2*0+1+2*d+1 = 2*d+2 by omega,ha]
      ring
    · rw [show 1+2*d+1 = 2*d+2 by omega,ha,
          show 2*d+2+1 = 2*1+1+2*d by omega]
      ring

theorem split_inf : gInf = dInf * aInf x := by
  apply tendsto_nhds_unique (glimit.comp (grow 0))
  have he : (gprod ∘ (fun n => 0+2*n)) = fun n => D n * A x n := by
    funext n
    rw [Function.comp_apply,gsplit _ (by decide)]
    simp [t]
  rw [he]
  exact Dlimit.mul (Alimit xvalid)

theorem shift_inf (s : ℕ) : aInf (t s) = (1-t s)*aInf (t (s+1)) := by
  have he := (Alimit (tvalid s)).comp (tendsto_add_atTop_nat 1)
  have hu : (A (t s) ∘ (fun d => d+1)) = fun d => (1-t s)*A (t (s+1)) d := by
    funext d
    rw [Function.comp_apply,Astart,tnext]
  rw [hu] at he
  exact tendsto_nhds_unique he (tendsto_const_nhds.mul (Alimit (tvalid _)))

theorem t_formula (s : ℕ) : t s = x*Q^s := by
  rw [t,pow_succ',xpow_two]

theorem infinite_factors (s : ℕ) : A x s * aInf (t s) = aInf x := by
  induction s with
  | zero => simp [t]
  | succ s ih => rw [Astep,mul_assoc,← t_formula,← shift_inf,ih]

theorem entrance_split (s : ℕ) : entrance s = mainC s * aInf (t s) := by
  rw [entrance,mainC,← infinite_factors s]
  ring

theorem mainC_pos (s : ℕ) : 0 < mainC s :=
  div_pos (mul_pos (qpos _) (Apos xlt _)) (gpos _)
theorem entrance_pos (s : ℕ) : 0 < entrance s :=
  div_pos (mul_pos (qpos _) (aInf_pos xvalid)) (gpos _)

theorem entry_limit (j : ℕ) :
    Tendsto (fun l => law (j+2*l) j) atTop (𝓝 (entrance j)) := by
  have he := (tendsto_const_nhds (x := q j) |>.mul
    (glimit.comp (grow j))).div (tendsto_const_nhds (x := gprod j) |>.mul Dlimit)
      (mul_pos (gpos j) dInf_pos).ne'
  have h : q j * gInf / (gprod j * dInf) = entrance j := by
    rw [split_inf,entrance]
    have hd := dInf_pos
    have hj := gpos j
    field_simp
  rw [h] at he
  simp only [kernel,entry]
  exact he

end Levels.Mat
