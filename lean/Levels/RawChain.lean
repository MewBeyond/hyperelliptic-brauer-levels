import Levels.PrefixLimit
import Levels.Peel
import Levels.TraceMass

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem seen_zero (e : ℕ) (r : Trace) (w : Word) :
    seen e r 0 w ↔ e+2*height w = r 0 := by simp [seen,encode]

theorem rank_cast {e j : ℕ} {a : ℝ} (he : e ≤ 1) (ha : j%2 ≠ e → a = 0) (i : ℕ) :
    a * law (e+2*((j-e)/2)) i = a * law j i := by
  by_cases h : j%2=e
  · rw [show e+2*((j-e)/2)=j by omega]
  · simp [ha h]

variable {e : ℕ} (he : e ≤ 1)
include he

theorem next_prefix (d : ℕ) (r : Trace) (n : ℕ) :
    (post e d).prob (seen e r n) = law (e+2*d) (r 0) * transitionProduct r n := by
  induction n generalizing d r with
  | zero =>
    have ht := next_peel he d (r 0) (fun _ => True)
    simpa only [funext (fun w => propext (seen_zero e r w)),and_true,
      Mass.all,transitionProduct,range_zero,prod_empty,mul_one] using ht
  | succ n ih =>
    rw [funext (fun w => propext (seen_step e w r n)),
      next_peel he d _ (seen e (fun j => r (j+1)) n),ih,prod_step,← mul_assoc,← mul_assoc]
    exact congrArg (· * _) (rank_cast (j := r 0) he
      (fun h => wrong_parity (e+2*d) (r 0) (by omega)) (r 1))

theorem chain_prefix (r : Trace) (n : ℕ) :
    (pre e).prob (seen e r n) = startRank e (r 0) * transitionProduct r n := by
  cases n with
  | zero =>
    have ht := start_peel he (r 0) (fun _ => True)
    simpa only [funext (fun w => propext (seen_zero e r w)),and_true,
      Mass.all,transitionProduct,range_zero,prod_empty,mul_one] using ht
  | succ n =>
    rw [funext (fun w => propext (seen_step e w r n)),
      start_peel he _ (seen e (fun j => r (j+1)) n),next_prefix he,
      prod_step,← mul_assoc,← mul_assoc]
    exact congrArg (· * _) (rank_cast (j := r 0) he
      (a := startRank e (r 0)) (fun h => if_neg h) (r 1))

theorem chain_limit (r : Trace) : Tendsto
    (fun n => startRank e (r 0) * transitionProduct r n) atTop
    (𝓝 (((model e he).map (encode e)).w r)) := by
  rw [model_eq]
  exact (seen_limit e r).congr' (Eventually.of_forall fun n => chain_prefix he r n)

omit he in
def raw (e : ℕ) (r : Trace) :=
  limUnder atTop (fun n => startRank e (r 0) * transitionProduct r n)

theorem raw_eq (r : Trace) :
    raw e r = ((model e he).map (encode e)).w r := (chain_limit he r).limUnder_eq

end Levels.Path
