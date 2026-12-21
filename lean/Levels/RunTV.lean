import Levels.RunMass

noncomputable section

namespace Levels.Path

open Mat Filter Topology

def runTV (e : ℕ) {h : ℕ} (hh : 0 < h) (b : ℕ) :=
  variation (runLaw e h b) (waiting e hh).prob

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)
include he hh

theorem run_distance (b : ℕ) (P : ℕ → Prop) :
    |runLaw e h b P - (waiting e hh).prob P| ≤
      (deep e h (b+1) - q (e+2*h)*deep e h b)/deep e h b := by
  rw [← run_prob he hh,← run_gain he hh]
  exact Mass.deficit_bound (run_le he hh b) (run_ge he hh b) P

theorem run_exact (b : ℕ) : runTV e hh b =
    (deep e h (b+1) - q (e+2*h)*deep e h b)/deep e h b := by
  rw [runTV,← funext (run_prob he hh b),← run_gain he hh]
  exact Mass.single_deficit (run_le he hh b) (run_ge he hh b)

theorem run_sharp :
    Tendsto (fun b => runTV e hh b / t (e+2*h)^b) atTop
      (𝓝 (second (e+2*h) * (q (e+2*h) - q (e+2*h+2)) / mainC (e+2*h))) := by
  have ht := scaled_limit (qpos _).le (gap _) (gain_estimate he hh)
  rw [second_mul]
  apply (ht.div (normalized_limit he hh) (mainC_pos _).ne').congr'
  apply Eventually.of_forall
  intro b
  simp only [Pi.div_apply]
  rw [run_exact he hh,rate]
  have hq := qpos (e+2*h)
  have ht' := tpos (e+2*h)
  have hd := deep_pos he hh b
  field_simp

end Levels.Path
