import Levels.Products

noncomputable section

open Finset

namespace Levels.Mat

open Filter Topology

def gInf := ⨅ n, gprod n
def dInf := ⨅ n, D n
def aInf (u : ℝ) := ⨅ n, A u n

def Admissible (u : ℝ) := 0 ≤ u ∧ u ≤ x

variable {u : ℝ}

theorem Admissible.lt (h : Admissible u) : u < 1 := h.2.trans_lt xlt
theorem Admissible.shift (h : Admissible u) : Admissible (u*Q) :=
  ⟨mul_nonneg h.1 Qpos.le,(mul_le_of_le_one_right h.1 Qlt.le).trans h.2⟩
theorem Admissible.tilt (h : Admissible u) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Admissible (z*u) :=
  ⟨mul_nonneg hz.1 h.1,(mul_le_of_le_one_left h.1 hz.2).trans h.2⟩

theorem tvalid (s : ℕ) : Admissible (t s) := by
  refine ⟨(tpos s).le,?_⟩
  exact (pow_le_pow_of_le_one xpos.le xlt.le (by omega : 1 ≤ 2*s+1)).trans_eq (pow_one _)

theorem le_D (n : ℕ) : gprod n ≤ D n := by
  apply prod_le_prod (fun _ _ => sub_nonneg.mpr (xpow_le _))
  intro i _
  rw [← xpow_two]
  exact sub_le_sub_left (pow_le_pow_of_le_one xpos.le xlt.le (by omega)) _

theorem le_A (h : Admissible u) (n : ℕ) : gprod n ≤ A u n := by
  apply prod_le_prod (fun _ _ => sub_nonneg.mpr (xpow_le _))
  intro i _
  apply sub_le_sub_left
  rw [← xpow_two,pow_succ' x i]
  exact mul_le_mul h.2 (pow_le_pow_of_le_one xpos.le xlt.le (by omega))
    (xpow _).le xpos.le

theorem glimit : Tendsto gprod atTop (𝓝 gInf) :=
  tendsto_atTop_ciInf ganti ⟨0,by rintro _ ⟨n,rfl⟩; exact (gpos n).le⟩
theorem Dlimit : Tendsto D atTop (𝓝 dInf) :=
  tendsto_atTop_ciInf Danti ⟨0,by rintro _ ⟨n,rfl⟩; exact (Dpos n).le⟩
theorem Alimit (hu : Admissible u) : Tendsto (A u) atTop (𝓝 (aInf u)) :=
  tendsto_atTop_ciInf (Aanti hu.1 hu.lt)
    ⟨0,by rintro _ ⟨n,rfl⟩; exact (Apos hu.lt n).le⟩

theorem gInf_lower : 1/4 ≤ gInf :=
  le_ciInf fun n => (glower n).le

theorem gInf_pos : 0 < gInf := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) gInf_lower
theorem dInf_pos : 0 < dInf := gInf_pos.trans_le
  (le_of_tendsto_of_tendsto glimit Dlimit (Eventually.of_forall le_D))
theorem aInf_pos (h : Admissible u) : 0 < aInf u := gInf_pos.trans_le
  (le_of_tendsto_of_tendsto glimit (Alimit h) (Eventually.of_forall (le_A h)))

theorem aInf_le (h : Admissible u) (d : ℕ) : aInf u ≤ A u d :=
  le_of_tendsto (Alimit h) ((eventually_ge_atTop d).mono fun _ hd => Aanti h.1 h.lt hd)

theorem grow (j : ℕ) : Tendsto (fun n : ℕ => j + 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ j + 2*n by omega) tendsto_id

end Levels.Mat
