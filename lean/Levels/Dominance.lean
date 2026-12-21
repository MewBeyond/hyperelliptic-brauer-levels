import Levels.CutWords
import Levels.JoinWeights
import Levels.Injection
import Levels.Conditional

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {e : ℕ} (he : e ≤ 1)
include he

theorem packed_bound (k b : ℕ) (p v : Word) (hp : b < p.length)
    (hv : height v ≤ k+1) : (pre e).w (up (k+1) p ++ v) ≤
    mainC (e+2*(k+1)) * q (e+2*(k+1))^b * (pair e (k+1)).w (putBack k b p v) := by
  have hn : p ≠ [] := List.length_pos_iff.mp (by omega)
  refine (raised_bound he (k+1) p v hn hv).trans_eq ?_
  change _ * ((pre _).w p * (post _ _).w v) = _ *
    ((pre _).w p * (post e (k+1)).w (List.replicate (p.length-(b+1)) k ++ v))
  rw [post_holds he,show p.length-1 = b+(p.length-(b+1)) by omega,pow_add]
  ring

variable {h : ℕ} (hh : 0 < h)
include hh

theorem overshoot_embeds (b : ℕ) (B : ℕ → Prop) :
    above e h b B ≤ mainC (e+2*h) * q (e+2*h)^b * omitted e h b B := by
  obtain _|k := h
  · omega
  apply Mass.embed _ _ _ _ (restitch (k+1) b)
    (mul_pos (mainC_pos _) (pow_pos (qpos _) _)).le
  intro w hw hx
  obtain ⟨v,hv,heq⟩ := chop (k+1) w
  have hp := cut_high (pre_sorted hw) hx.1
  refine ⟨putBack k b (highWord (k+1) w) v,(stitch_back _ _ _ _).trans heq,
    ⟨hp,?_⟩,?_⟩
  · rw [putBack_size _ _ hp,heq]
    exact hx.2
  · have ht := packed_bound he k b _ v hp hv
    rwa [heq] at ht

theorem dominated (b : ℕ) (B : ℕ → Prop) :
    joint e h b B ≤ mainC (e+2*h) * q (e+2*h)^b * limitLaw e h B := by
  rw [cut_joint he hh,mul_sub]
  linarith only [overshoot_embeds he hh b B]

theorem signed (b : ℕ) : deep e h b ≤ mainC (e+2*h) * q (e+2*h)^b := by
  simpa only [joint_all,limit_all,mul_one] using dominated he hh b (fun _ => True)

end Levels.Path
