import Levels.Corner
import Levels.Cut

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {e : ℕ} (he : e ≤ 1)
include he

theorem entry_mul (h : ℕ) :
    mainC (e+2*h) * aInf (t (e+2*h)) * (A (t e) h * D h) =
      aInf (t e) * q (e+2*h) := by
  rw [← entrance_split,entrance_expr he,block_eq he,mul_comm (A _ h),
    div_mul_cancel₀ _ (mul_pos (Dpos h) (Apos (tvalid e).lt h)).ne']

theorem post_holds (k j : ℕ) (v : Word) :
    (post e (k+1)).w (List.replicate j k ++ v) =
      q (e+2*(k+1))^j * (post e (k+1)).w v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,post_cons he,holding,ih,
      pow_succ',mul_assoc]

theorem raised_bound (h : ℕ) (p v : Word) (hp : p ≠ []) (hv : height v ≤ h) :
    (pre e).w (up h p ++ v) ≤
      mainC (e+2*h) * q (e+2*h)^(p.length-1) * (pair e h).w (p,v) := by
  apply le_trans (mul_le_mul_of_nonneg_left (raise_ineq he h p v hp hv)
    (aInf_pos (tvalid e)).le)
  apply le_of_eq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp
  have hx := entry_mul he h
  let s := e+2*h
  have hq : q s ^ p.length = q s * q s ^ (p.length-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hpos]
  change aInf (t e) * (q s^p.length * W (t s) p * (gate h (height v) * W (t e) v)) =
    mainC s * q s^(p.length-1) * ((aInf (t s)*W (t s) p) *
    (A (t e) h * (D h * gate h (height v)) * W (t e) v))
  rw [hq]
  calc
    _ = (aInf (t e) * q s) *
        (q s^(p.length-1)*W (t s) p*gate h (height v)*W (t e) v) := by ring
    _ = _ := by rw [← hx]; dsimp only [s]; ring

end Levels.Path
