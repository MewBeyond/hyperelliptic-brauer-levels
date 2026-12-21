import Levels.MinOrder

noncomputable section

open Finset

namespace Levels.Family

open Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c D : ℝ}
  (hg : 2 ≤ g) (ha : F.Arithmetic) (hs : F.Smith e c D) {h : ℕ} (hh : 0 < h)
include hg ha hs hh

theorem shape_estimate :
    ∀ᶠ H in atTop, ∀ b,
      |(F.sample H).shapeProb h b - entrance (e+2*h)*q (e+2*h)^b*law (e+2*h) e| ≤
        D * eta c H :=
  hs.2.2.mono fun H hS => Batch.shape_error hg (ha.on_sample H) hS hh

theorem prescribed (b : ℕ) :
    ∀ᶠ H in atTop, ∃ χ, F.eligible H χ ∧ Nonempty ((F.twist χ).G ≃+ Rectangle (2*h) b) ∧
      ∃ x : (F.twist χ).G, addOrderOf x = 2 ∧ ∀ i, ((F.twist χ).D x).Survives i ↔ i ≤ b := by
  have hx : law (e+2*h) e = A (t e) h :=
    (congrFun (after_eq hs.parity h) []).trans (cond_nil _ _)
  have hu : 0 < law (e+2*h) e := hx.symm ▸ Apos (tvalid e).lt h
  have ht := (eta_zero hs.1).const_mul D
  rw [mul_zero] at ht
  filter_upwards [hs.2.2,ht.eventually_lt_const
    (mul_pos (mul_pos (entrance_pos (e+2*h)) (pow_pos (qpos (e+2*h)) b)) hu)] with H hS hH
  obtain ⟨χ,hr⟩ := Batch.shape_exists hg (ha.on_sample H) hS hh hH
  exact ⟨χ.val,χ.property,hr,first_at (ha.on_sample H χ).marked hg (by omega) hr⟩

theorem shape_limit {b : ℝ → ℕ} (hb : Window b) :
    Tendsto (fun H => (F.sample H).shapeProb h (b H) / (F.sample H).deepProb h (b H)) atTop
      (𝓝 (entrance (e+2*h)*law (e+2*h) e/mainC (e+2*h))) := by
  let s := e+2*h
  have hl : Tendsto (fun H => (F.sample H).shapeProb h (b H)/q s^(b H)) atTop
      (𝓝 (entrance s*law s e)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hb.error hs.1 (qpos s) D))
    filter_upwards [shape_estimate hg ha hs hh] with H hS
    simp only [Real.dist_eq]
    rw [div_sub' (pow_pos (qpos _) _).ne',abs_div,
      abs_of_pos (pow_pos (qpos _) _),← mul_assoc,mul_comm (q _^_)]
    exact div_le_div_of_nonneg_right (hS _) (pow_pos (qpos _) _).le
  apply (hl.div (relative_asymptotic hg ha hs hh hb) (mainC_pos _).ne').congr'
  apply Eventually.of_forall
  intro H
  exact div_div_div_cancel_right₀ (pow_pos (qpos s) (b H)).ne' _ _

end Levels.Family
