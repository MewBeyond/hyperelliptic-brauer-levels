import Levels.Propagation

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- A product estimate with the remainder retained at the right endpoint. -/
theorem g_compare (s m : ℕ) :
    gprod s * (1 - x^s + x^(s+m)) ≤ gprod (s+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,gstep,mul_one_sub]
    have hu := mul_le_mul_of_nonneg_right
      (ganti (Nat.le_add_right s m)) (xpow (s+m+1)).le
    rw [pow_succ] at hu ⊢
    unfold x at *
    linarith only [ih,hu]

theorem strong {s : ℕ} (hs : 2 ≤ s) (m : ℕ) : q s ≤ law (s+2*m) s := by
  by_cases hm : m = 0
  · simp [hm,holding]
  rw [kernel,entry,le_div_iff₀ (mul_pos (gpos _) (Dpos _))]
  apply mul_le_mul_of_nonneg_left _ (qpos _).le
  refine le_trans (mul_le_mul_of_nonneg_left (Danti (show 1 ≤ m by omega))
    (gpos s).le) ?_
  apply le_trans _ (g_compare s (2*m))
  apply mul_le_mul_of_nonneg_left _ (gpos _).le
  have hu : x^s ≤ x^2 := pow_le_pow_of_le_one xpos.le xlt.le hs
  rw [show D 1 = 1 - x^2 by rw [Dstep 0,Dzero,pow_one,x2,one_mul]]
  linarith only [hu,xpow (s+2*m)]

def gain (s : ℕ) := law (s+2) s + q (s+2) - q s
theorem gain_lower {s : ℕ} (hs : 2 ≤ s) : q (s+2) ≤ gain s := by
  unfold gain
  linarith only [strong hs 1]

theorem gain_pos {s : ℕ} (hs : 2 ≤ s) : 0 < gain s := (qpos _).trans_le (gain_lower hs)

variable {e : ℕ} (he : e ≤ 1)
include he

theorem forward_ge {h d : ℕ} (hh : 0 < h) (hd : h ≤ d) :
    q (e+2*h) ≤ forward e d h := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  have ht := strong (show 2 ≤ e+2*h by omega) m
  rw [show e+2*h+2*m=e+2*(h+m) by omega,← post_first he] at ht
  exact ht.trans ((post e _).mono fun _ _ hp => hp.ge)

theorem forward_next (h : ℕ) :
    forward e (h+1) h = q (e+2*h) + gain (e+2*h) := by
  have ht : forward e (h+1) h =
      (post e (h+1)).prob (fun v => height v = h) + forward e (h+1) (h+1) := by
    rw [forward,(post e (h+1)).split _ (fun v => height v = h)]
    congr 1
    · exact Mass.congr _ fun _ _ => by omega
    · exact Mass.congr _ fun _ _ => by omega
  rw [ht,post_first he,forward_self he,gain,show e+2*(h+1)=e+2*h+2 by omega]
  ring

theorem gain_le (h : ℕ) : gain (e+2*h) ≤ 1 := by
  have hh := forward_le e (h+1) h
  rw [forward_next he] at hh
  linarith only [hh,qpos (e+2*h)]

end Levels.Path
