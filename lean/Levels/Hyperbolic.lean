import Levels.Orthogonal
import Levels.WidthSum

noncomputable section

open Finset

namespace Levels

open scoped Classical

/-- At each step both cyclic directions have the same order, their pairing is
exactly the indicated generator, and the remainder carries the restricted form. -/
inductive Hyperbolic : ∀ {G : Type} [AddCommGroup G], Pairing G → Prop where
  | nil {G : Type} [AddCommGroup G] {p : Pairing G} (h : Subsingleton G) : Hyperbolic p
  | split {G : Type} [AddCommGroup G] [Finite G] {p : Pairing G} {x y : G} {e : ℕ}
      {f g : Cyc e →+ G} (he : 0 < e) (alt : Alternating p)
      (hp : p x y = unitValue (2^e)) (hf : f 1 = x) (hg : g 1 = y)
      (bij : Function.Bijective (combine p x y f g))
      (tail : Hyperbolic (restrictPair p (perp p x y))) : Hyperbolic p

variable {G : Type} [AddCommGroup G] {p : Pairing G}

theorem decompose [Finite G] (hp : Primary G) (ha : Alternating p) (hs : Separates p) :
    Hyperbolic p := by
  suffices aux : ∀ n : ℕ, ∀ {U : Type} [AddCommGroup U] [Finite U] {u : Pairing U},
      Nat.card U ≤ n → Primary U → Alternating u → Separates u → Hyperbolic u from
    aux (Nat.card G) le_rfl hp ha hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ u hu hi hu' hk
    rcases subsingleton_or_nontrivial U with hz|hz
    · exact .nil hz
    obtain ⟨e,he,hb,x,y,hxy⟩ := maximal_pair hi hk
    obtain ⟨f,hf⟩ := from_cyclic (hb x)
    obtain ⟨g,hg⟩ := from_cyclic (hb y)
    have hbij := combine_bijective hu' hxy hf hg hb
    have lt := (perp_smaller he hbij).trans_le hu
    exact .split he hu' hxy hf hg hbij
      (ih _ lt le_rfl (restrict_primary hi _) (restrict_alt hu' _)
        (restrict_separates hu' hk hf hg hbij.2))

theorem Hyperbolic.paired (h : Hyperbolic p) (i : ℕ) :
    Even (width G i) := by
  induction h with
  | @nil U _ _ hz =>
    letI := hz
    rw [width_eq_zero.mpr (fun _ _ => @Subsingleton.elim U hz _ _)]
    exact ⟨0,rfl⟩
  | @split U _ _ u x y e f g he alt hp hf hg bij tail ih =>
    have hw := width_iso (AddEquiv.ofBijective _ bij)
    rw [← hw,width_sum,width_sum]
    obtain ⟨m,hm⟩ := ih
    exact ⟨width (Cyc e) i + m,by omega⟩

theorem Twist.Good.paired {g : ℕ} {A : Twist g} (h : A.Good) (i : ℕ) :
    Even (width A.G i) := by
  letI := (h.marked 0).finite
  exact (decompose (h.marked 0).primary (h.marked 0).alt h.duality).paired i

end Levels
