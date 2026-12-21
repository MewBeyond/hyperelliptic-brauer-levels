import Levels.ProductMass

noncomputable section

open Finset

namespace Levels

open Filter Topology

namespace Mass

variable {α : Type} (μ : Mass α)

theorem sum_small (f : α → ℕ) (n : ℕ) :
    ∑ i ∈ range n, μ.prob (fun z => f z = i) = μ.prob (fun z => f z < n) := by
  induction n with
  | zero => simp [prob,pay]
  | succ n ih =>
    rw [sum_range_succ,ih,μ.split (fun z => f z < n+1) (fun z => f z < n)]
    congr 1 <;> exact μ.congr fun _ _ => by omega

theorem cdf (f : α → ℕ) :
    Tendsto (fun n => μ.prob (fun z => f z < n)) atTop (𝓝 1) := by
  have ht := (μ.sum_of_fibers f (fun _ => True)).tendsto_sum_nat
  simpa only [true_and,μ.all,μ.sum_small f] using ht

theorem cdf_add (f : α → ℕ) :
    Tendsto (fun n => μ.prob (fun z => f z < n+1)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (μ.cdf f) tendsto_const_nhds
  · intro n
    exact μ.mono fun _ _ h => h.trans (Nat.lt_succ_self n)
  · exact fun _ => μ.le_one _
end Mass

end Levels
