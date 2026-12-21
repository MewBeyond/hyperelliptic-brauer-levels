import Levels.Profiles
import Levels.SharpTV

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def reconnect (k b : ℕ) (z : Word × Word) : Word :=
  if z.1.length ≤ b then fill k b z.1 z.2 else restitch (k+1) b z

def bothMass (e h b : ℕ) (P : Profile → Prop) :=
  (pre e).prob fun w => h ≤ index w b ∧ P (view e h b w)

def conditioned (e h b : ℕ) (P : Profile → Prop) := bothMass e h b P / deep e h b
def independent (e h : ℕ) (P : Profile → Prop) := (pair e h).prob fun z => P (ideal e z)
def fullTV (e h b : ℕ) := variation (conditioned e h b) (independent e h)

theorem both_le (e h b : ℕ) (P : Profile → Prop) : bothMass e h b P ≤ deep e h b :=
  (pre e).mono fun _ _ hi => hi.1

theorem both_complement (e h b : ℕ) (P : Profile → Prop) :
    deep e h b - bothMass e h b P = bothMass e h b (fun z => ¬P z) := by
  unfold bothMass deep
  rw [(pre e).split (fun w => h ≤ index w b) (fun w => P (view e h b w)),add_sub_cancel_left]

theorem independent_complement (e h : ℕ) (P : Profile → Prop) :
    1 - independent e h P = independent e h (fun z => ¬P z) := by
  apply sub_eq_of_eq_add; rw [add_comm]
  exact ((pair e h).total_split (fun z => P (ideal e z))).symm

theorem view_inverse {e k b : ℕ} (he : e ≤ 1) {w : Word}
    (hm : Antitone (index w)) (hw : k+1 ≤ index w b) :
    ∃ z, reconnect k b z = w ∧ ideal e z = view e (k+1) b w ∧
      (pre e).w w ≤ mainC (e+2*(k+1))*q (e+2*(k+1))^b * (pair e (k+1)).w z := by
  obtain hx|hx := hw.eq_or_lt
  · obtain ⟨p,v,hp,rfl⟩ := unfill hm hx.symm
    have hv (j) : index v j ≤ k+1 := by
      rw [← next_fill k b hp v j,hx]
      exact hm (by omega)
    exact ⟨(p,v),if_pos hp,(view_fill e k b hp hv).symm,(fill_factor he k b hp v).le⟩
  · obtain ⟨v,hv,heq⟩ := chop (k+1) w
    let p := highWord (k+1) w
    have hp : b < p.length := cut_high hm hx
    have h₀ : Antitone (index (up (k+1) p ++ v)) := by rw [heq]; exact hm
    have ht (j : ℕ) : index v j ≤ k+1 := by
      have hu := h₀ (show p.length ≤ p.length+j by omega)
      rw [index_up,index_up,if_neg (by omega),if_neg (by omega),
        Nat.add_sub_cancel_left,Nat.sub_self,index_zero] at hu
      exact hu.trans hv
    refine ⟨putBack k b p v,?_,?_,?_⟩
    · exact (if_neg hp.not_ge).trans ((stitch_back k b p v).trans heq)
    · exact (view_above e k b hp ht).symm.trans (congrArg (view e (k+1) b) heq)
    · have hz := packed_bound he k b p v hp hv
      rwa [heq] at hz

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem both_dominated (b : ℕ) (P : Profile → Prop) :
    bothMass e h b P ≤ mainC (e+2*h) * q (e+2*h)^b * independent e h P := by
  obtain _|k := h
  · omega
  apply Mass.embed _ _ _ _ (reconnect k b) (mul_pos (mainC_pos _) (pow_pos (qpos _) _)).le
  intro i hi hx
  obtain ⟨z,hz,hp,hm⟩ := view_inverse he (pre_sorted hi) hx.1
  exact ⟨z,hz,hp.symm ▸ hx.2,hm⟩

theorem profile_distance (b : ℕ) (P : Profile → Prop) :
    |conditioned e h b P - independent e h P| ≤
      discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) := by
  apply compare_complement (deep_pos he hh b) (mul_pos (mainC_pos _) (pow_pos (qpos _) _))
    (signed he hh b) (show 0 ≤ bothMass e h b P from (pre _).nn_prob _) (both_le _ _ _ _) (both_dominated he hh _ _)
  rw [both_complement,independent_complement]
  exact both_dominated he hh _ _

theorem full_upper (b : ℕ) :
    fullTV e h b ≤ discrepancy e h b / (mainC (e+2*h)*q (e+2*h)^b) :=
  variation_le (profile_distance he hh b)

end Levels.Path
