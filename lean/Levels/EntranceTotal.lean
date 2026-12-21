import Levels.SuffixTotal

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem gate_limit (j : ℕ) : Tendsto (fun n => D n * gate n j) atTop (𝓝 1) := by
  have hj : Tendsto (fun n : ℕ => n-j) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop (k+j)).mono fun m hm => by omega
  have hh := Dlimit.div (Dlimit.comp hj) dInf_pos.ne'
  rw [div_self dInf_pos.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [gate,if_pos hn,mul_one_div]
  rfl

theorem gate_bound (d j : ℕ) : D d * gate d j ≤ 1 := by
  unfold gate
  split
  · rw [mul_one_div]
    exact (div_le_one (Dpos _)).mpr (Danti (Nat.sub_le d _))
  · simp

variable {u : ℝ} (hu : Admissible u)

include hu

theorem prefix_limit (l : Word) : Tendsto (fun d => cond u d l) atTop (𝓝 (base u l)) := by
  have h := ((Alimit hu).mul (gate_limit (height l))).mul_const (W u l)
  rwa [mul_one] at h

theorem prefix_bounded (S : Finset Word) : ∑ l ∈ S, base u l ≤ 1 := by
  apply le_of_tendsto (tendsto_finset_sum (f := fun l d => cond u d l)
    S (fun l _ => prefix_limit hu l))
  apply Eventually.of_forall
  intro d
  exact (Summable.sum_le_tsum S (fun l _ => cond_nn hu d l)
    (cond_summable hu d)).trans_eq (suffix_total hu d)

theorem base_summable : Summable (base u) :=
  summable_of_sum_le (base_nn hu) (prefix_bounded hu)

theorem prefix_lb (d : ℕ) :
    aInf u / A u d ≤ ∑' l, base u l := by
  have h : ∀ l, aInf u / A u d * cond u d l ≤ base u l := by
    intro l
    rw [cond,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (Apos hu.lt _).ne']
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (aInf_pos hu).le (gate_bound _ _)) (Wnn hu.1 _)
  have h2 := ((cond_summable hu d).mul_left (aInf u / A u d)).tsum_le_tsum h
    (base_summable hu)
  rwa [tsum_mul_left,suffix_total hu,mul_one] at h2

theorem base_total : ∑' l, base u l = 1 := by
  refine le_antisymm (hasSum_le_of_sum_le (base_summable hu).hasSum (prefix_bounded hu)) ?_
  have h := (tendsto_const_nhds (x := aInf u)).div (Alimit hu) (aInf_pos hu).ne'
  rw [div_self (aInf_pos hu).ne'] at h
  exact le_of_tendsto h (Eventually.of_forall (prefix_lb hu))

theorem base_sum : HasSum (base u) 1 :=
  (base_total hu) ▸ (base_summable hu).hasSum

end Levels.Path
