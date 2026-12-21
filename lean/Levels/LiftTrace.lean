import Levels.Widths

noncomputable section

open Finset

namespace Levels

abbrev Trace := ℕ → ℕ

def liftTrace (i : ℕ) (d : Trace) : Trace := fun b => if b ≤ i then 1 else 2 * d b

variable {G : Type} [AddCommGroup G]

theorem traj_even {b : ℕ} {x : G} (hx : x ∉ layer G b) :
    2 ∣ trajectory x b := by
  have hd : trajectory x b ∣ 2^b := residue_dvd.mpr (mem_mult.mpr ⟨x,rfl⟩)
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases a with
  | zero => exact (hx (residue_one.mp ha)).elim
  | succ a => exact ha.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero _)

theorem trajectory_step [Finite G] {b : ℕ} {x : G} (hx : x ∉ layer G b) :
    trajectory x b = 2 * trajectory ((2 : ℕ) • x) b := by
  have hd := traj_even hx
  unfold trajectory residueOrder at *
  rw [map_nsmul, addOrderOf_nsmul, Nat.gcd_eq_right hd, Nat.mul_div_cancel' hd]

theorem trace_lift [Finite G] {i : ℕ} {x : G}
    (hi : x ∈ layer G i) (hn : x ∉ layer G (i+1)) :
    trajectory x = liftTrace i (trajectory ((2 : ℕ) • x)) := by
  funext b
  unfold liftTrace
  split
  next hb => exact residue_one.mpr (layer_anti hb hi)
  next hb => exact trajectory_step (fun he => hn (layer_anti (Nat.lt_of_not_ge hb) he))

theorem trace_zero : trajectory (0 : G) = fun _ => 1 := by
  funext b
  exact residue_one.mpr (AddSubgroup.zero_mem _)

end Levels
