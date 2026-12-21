import Levels.MetricTransfer
import Levels.Window

noncomputable section

open Finset

namespace Levels

open scoped Classical

open Mat Path Filter Topology

/-- The sign is encoded additively, with 0 for the trivial sign. Open
fibres express continuity into a discrete group. -/
abbrev Quadratic (Γ : Type) [Group Γ] [TopologicalSpace Γ] :=
  {χ : Γ → Bit // (∀ a b, χ (a*b) = χ a + χ b) ∧ ∀ u, IsOpen {a | χ a = u}}

namespace Quadratic

def trivialChar (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Quadratic Γ :=
  ⟨fun _ => 0,fun _ _ => (zero_add _).symm,by
    intro u
    by_cases h : (0 : Bit) = u
    · subst u; simp
    · simp [h]⟩

end Quadratic

/-- Arithmetic interpretation in the conventions. D and I represent the chosen
decomposition and inertia groups inside the absolute Galois group. A global
extension of the prescribed tuple serves only to specify its restrictions. -/
structure Family (g : ℕ) where
  Γ : Type
  [grp : Group Γ]
  [top : TopologicalSpace Γ]
  Place : Type
  S : Finset Place
  D : Place → Set Γ
  I : Place → Set Γ
  norm : Place → ℕ
  seed : Quadratic Γ
  twist : Quadratic Γ → Twist g

attribute [instance] Family.grp Family.top

namespace Family

variable {g : ℕ} (F : Family g)

def matchesAtS (χ : Quadratic F.Γ) :=
  ∀ v ∈ F.S, ∀ σ ∈ F.D v, χ.val σ = F.seed.val σ

def ramified (χ : Quadratic F.Γ) (v : F.Place) :=
  v ∉ F.S ∧ ∃ σ ∈ F.I v, χ.val σ ≠ 0

def eligible (H : ℝ) (χ : Quadratic F.Γ) : Prop :=
  F.matchesAtS χ ∧ ∃ T : Finset F.Place,
    (∀ v, v ∈ T ↔ F.ramified χ v) ∧ ((∏ v ∈ T, F.norm v : ℕ) : ℝ) ≤ H

def sample (H : ℝ) : Batch g where
  I := {χ // F.eligible H χ}
  twist χ := F.twist χ.val

theorem seed_matches : F.matchesAtS F.seed := fun _ _ _ _ => rfl

theorem trivial_eligible {H : ℝ} (h : 1 ≤ H) :
    F.eligible H (Quadratic.trivialChar F.Γ) ↔
      F.matchesAtS (Quadratic.trivialChar F.Γ) := by
  refine ⟨And.left,fun he => ⟨he,∅,?_,?_⟩⟩
  · simp [ramified,Quadratic.trivialChar]
  · simpa only [prod_empty,Nat.cast_one] using h

theorem ramified_unique {χ : Quadratic F.Γ} {T U : Finset F.Place}
    (ht : ∀ v, v ∈ T ↔ F.ramified χ v) (hu : ∀ v, v ∈ U ↔ F.ramified χ v) : T = U :=
  Finset.ext fun v => (ht v).trans (hu v).symm

def Arithmetic := ∀ χ, F.matchesAtS χ → (F.twist χ).Good

def Smith (e : ℕ) (c D : ℝ) :=
    0 < c ∧ 0 < D ∧ ∀ᶠ H in atTop, (F.sample H).SequenceBound e (D * eta c H)

variable {F : Family g}

theorem Arithmetic.on_sample (ha : F.Arithmetic) (H : ℝ) : (F.sample H).Arithmetic :=
  fun χ => ha χ.val χ.property.1

theorem Smith.parity {e : ℕ} {c D : ℝ} (hs : F.Smith e c D) : e ≤ 1 := by
  obtain ⟨_,h⟩ := hs.2.2.exists
  exact h.parity

end Family

end Levels
