import Levels.Tables
import Levels.TraceCount

noncomputable section

open Finset

namespace Levels

theorem Primary.size {G : Type} [AddCommGroup G] [Finite G] (p : Primary G) :
    Nat.card G = 2 ^ massLog (width G) := by
  have hk (x : G) : (2 ^ cutoff (width G) : ℕ) • x = 0 :=
    p.layer_trivial (p.cut _ le_rfl) (mem_mult.mpr ⟨x,rfl⟩)
  have he := killed_count (G := G) (cutoff (width G)) 0
  rw [countAt_zero, number_all hk] at he
  exact he

theorem Primary.log_size {G : Type} [AddCommGroup G] [Finite G] (p : Primary G) :
    Nat.log 2 (Nat.card G) = massLog (width G) := by
  rw [p.size, Nat.log_pow (by decide : 1 < 2)]

variable {G : Type} [AddCommGroup G] {g : ℕ}

abbrev Marked (G : Type) [AddCommGroup G] (g : ℕ) := G → Site G g

def survivors (D : Marked G g) (a b : ℕ) : ℕ :=
  number (fun x => addOrderOf x = 2^a ∧ (D x).Survives b)

def witnesses (D : Marked G g) (k b : ℕ) : Prop :=
  ∃ v : Fin k → ↥(slice G 0), LinearIndependent Bit v ∧
    ∀ i, (D (v i).val).Survives b

def valid (D : Marked G g) := ∀ x, (D x).Inputs x

variable {D : Marked G g}

theorem table_exact (hd : valid D) (hg : 2 ≤ g) (a b : ℕ) (ha : 0 < a) :
    survivors D a b = table (width G) a b := by
  letI := (hd 0).finite
  rw [← exact_count a b ha]
  apply number_congr
  intro x
  exact (and_congr_right fun _ => Site.full_test (hd x) hg b).trans and_comm

def toBase (G : Type) [AddCommGroup G] (b : ℕ) :
    ↥(slice G b) →ₗ[Bit] ↥(slice G 0) :=
  (AddSubgroup.inclusion (show slice G b ≤ slice G 0 from
    fun _ hx => mem_slice.mpr ⟨layer_zero _, (mem_slice.mp hx).2⟩)).toZModLinearMap 2

theorem toBase_inj (b : ℕ) : Function.Injective (toBase G b) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : ↥(slice G 0) => u.val) h)

theorem witness_iff (hd : valid D) (hg : 2 ≤ g) (k b : ℕ) :
    witnesses D k b ↔ k ≤ width G b := by
  letI := (hd 0).finite
  rw [← independent_iff]
  constructor
  · rintro ⟨v,hv,hs⟩
    let u : Fin k → ↥(slice G b) := fun i =>
      ⟨(v i).val,mem_slice.mpr ⟨(Site.full_test (hd _) hg b).mp (hs i), (v i).property.2⟩⟩
    exact ⟨u, LinearIndependent.of_comp (toBase G b) hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨toBase G b ∘ v, hv.map' (toBase G b)
      (LinearMap.ker_eq_bot.mpr (toBase_inj b)), fun i => ?_⟩
    exact (Site.full_test (hd _) hg b).mpr (mem_slice.mp (v i).property).1

end Levels
