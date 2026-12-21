import Levels.Products

noncomputable section

open Finset

namespace Levels.Mat

def entry (j l : ℕ) := q j * gprod (j+2*l) / (gprod j * D l)

theorem entry_pos (j l : ℕ) : 0 < entry j l :=
  div_pos (mul_pos (qpos _) (gpos _)) (mul_pos (gpos _) (Dpos _))

theorem diag (j : ℕ) : entry j 0 = q j := by
  simp [entry,(gpos j).ne']

theorem origin_step (l : ℕ) : entry 0 (l+1) = entry 1 l * (1-x^1) := by
  unfold entry
  have h : x^(1+2*l+1) = Q^(l+1) := by
    rw [show 1+2*l+1 = 2*(l+1) by omega,xpow_two]
  rw [show 0+2*(l+1) = 1+2*l+1 by omega,gstep (1+2*l),h,Dstep]
  have hp := sub_pos.mpr (xpow_lt (by decide : 0 < 1))
  have hq := sub_pos.mpr (Qpow_lt (Nat.succ_pos l))
  have hd := Dpos l
  rw [qzero,qone,gstep 0,gzero]
  field_simp
  simp

set_option maxHeartbeats 600000 in
theorem entry_step (j l : ℕ) :
    entry (j+1) (l+1) = entry j (l+1) * x^j + entry (j+2) l * (1-x^(j+2)) := by
  have he : x^(j+2*(l+1)+1) = x^(j+1)*Q^(l+1) := by
    rw [← xpow_two,← pow_add,show j+1+2*(l+1) = j+2*(l+1)+1 by omega]
  unfold entry
  rw [show j+1+2*(l+1) = j+2*(l+1)+1 by omega,
    show j+2+2*l = j+2*(l+1) by omega,gstep (j+2*(l+1)),he,
    gstep (j+1),gstep j,Dstep,qstep (j+1),qstep j]
  have hj := gpos j
  have hk := Dpos l
  have h1 := sub_pos.mpr (xpow_lt (Nat.succ_pos j))
  have h2 := sub_pos.mpr (xpow_lt (Nat.succ_pos (j+1)))
  have h3 := sub_pos.mpr (Qpow_lt (Nat.succ_pos l))
  field_simp
  ring

end Levels.Mat
