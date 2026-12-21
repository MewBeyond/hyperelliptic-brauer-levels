import Levels.CycleCount
import Levels.WideResults
import Levels.DelayRate
import Levels.Realization

/-!
# Scope of the arithmetic specialization

Fix a number field $K$, an integer $g\ge 2$ and a separable $f\in K[x]$ of degree $2g+1$ with splitting field $M$ and $\mathrm{Gal}(M/K)=S_{2g+1}$. Put $J=\mathrm{Jac}(y^2=f(x))$. Fix a finite set $S$ containing the infinite places, those above two, the bad places of $J$ and those ramified in $M/K$, with $(M/K,S,2)$ unpacked in Smith's sense. Fix globally realizable local quadratic characters on $S$. For sufficiently large $H$, count each matching quadratic character $\chi$ once with equal weight if $\prod_{v\notin S,\ \chi\ \mathrm{ramified}} Nv\le H$, allowing the trivial character. For $A=J^\chi$ let $\epsilon$ be the fixed parity of the two-Selmer dimension. Assume P2 for these twists. Count $A$-torsors up to $A$-equivariant isomorphism in $H^1(K,A)$. The joint error is in total variation and gives no unbounded moment estimate by itself. For fixed $h\ge1$ the relative depth asymptotics use $b\to\infty$ and $b=o(\sqrt{\log\log\log H})$. For growing width we require $h\to\infty$ and $(\epsilon+2h)^2(b+1)=o(\sqrt{\log\log\log H})$ with $b\ge0$.

## Interpretation of the data

This file states implications, conditional on separately named inputs.
There is no construction of the curve, the cohomology groups or the
rank comparison theorem here. The arguments take place after the
following identifications.

* Family uses the absolute Galois group with its topology. The fields
  D and I are the decomposition and inertia subgroups at chosen places.
  Use additive signs in the field of two elements. The seed is a global
  character realizing the prescribed tuple. The sample type includes
  each eligible character once. There is no second choice of a torsor.
* Twist.G is the two-primary subgroup of the Tate–Shafarevich group.
  One Site is supplied at each marked class x. Its B is the cohomological
  Brauer group, L the geometric group, T the geometric points of A,
  H the first cohomology of the dual and Y that of the geometric Picard
  group. Use the principal polarization to identify dual classes.
  LC means locally pulled back from the ground fields at every place.
  The bracket is the actual kernel of multiplication. Values is the
  additive rational circle. The comparison allows either sign.
* Site.Foundations uses P2 finiteness, the Kummer and Picard data,
  theta and duality, the comparison theorem, the constant maps with
  reciprocity and Creutz's subgroup theorem. The prescribed value of
  P2 Proposition 30.3 follows from these inputs in Realization. The
  alternative, shorter interface Site.Inputs takes that value directly.
* The arithmetic Kummer quotient is from the infinite Selmer group.
  Its divisible kernel has first layer of dimension the given rank.
  The rank sequence uses the images of the successive finite kernels.
  Index i of a trace means column i+1. For a Report, counts i b means
  exact period 2^(i+1) at level b. The trajectory multiset is its
  multiplicity function on entire sequences.
* The only family estimate in Inputs is the sum of the absolute errors
  over nonincreasing rank sequences. It uses the fixed parity branch
  of Smith II, with the finite probabilities defined by counting forms.
  Verifying unpacking and matching the local conditions to Smith are
  arithmetic steps in the article.
* Words omit all trailing zero parts. A letter j encodes the positive
  part j+1. The state is e plus twice the part. The parameter e is the
  parity, h counts pairs of surviving classes and b starts at zero.
  Given survival at b, delay is the number of further consecutive
  levels with at least 2h independent surviving classes of order two.
  The law of the entire output is compared on all predicates.
-/

noncomputable section

namespace Levels.Article

open Finset Mat Path Filter Topology

variable {g e : ℕ} {F : Family g} {c : ℝ}

/-- This form of the interface needs no realized Brauer class. -/
structure Inputs (F : Family g) (e : ℕ) (c : ℝ) : Prop where
  genus : 2 ≤ g
  base : ∀ χ, F.matchesAtS χ → (F.twist χ).Base
  sequences : F.L1Estimate e c

theorem eligible_iff (F : Family g) (H : ℝ) (χ : Quadratic F.Γ) :
    F.eligible H χ ↔ (∀ v ∈ F.S, ∀ σ ∈ F.D v, χ.val σ = F.seed.val σ) ∧
      ∃ V : Finset F.Place, (∀ v, v ∈ V ↔ v ∉ F.S ∧ ∃ σ ∈ F.I v, χ.val σ ≠ 0) ∧
        ((∏ v ∈ V, F.norm v : ℕ) : ℝ) ≤ H := Iff.rfl

theorem detection {A : Twist g} (hg : 2 ≤ g) (h : A.Base) (x : A.G) (b : ℕ) :
    (∃ P : (A.D x).Adele, ∀ z : (A.D x).B, (2^b : ℕ) • z = 0 →
      (A.D x).eval P z = 0) ↔ ∃ u : A.G, (2^b : ℕ) • u = x :=
  Site.full_test (h.geometry x).inputs hg b

theorem trajectory_image {A : Twist g} (hg : 2 ≤ g) (h : A.Base) (x : A.G)
    (P : (A.D x).Adele) (b : ℕ) (v : Values) :
    (∃ z : (A.D x).B, (2^b : ℕ) • z = 0 ∧ z ∈ (A.D x).LC ∧
      (A.D x).eval P z = v) ↔ ∃ j < trajectory x b, j • unitValue (trajectory x b) = v := by
  letI := (h.geometry x).finite
  rw [← value_span (residue_order_pos _ x)]
  exact Site.image (h.geometry x).inputs hg b P v

theorem period_table {A : Twist g} (hg : 2 ≤ g) (h : A.Base) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    number (fun x : A.G => addOrderOf x = 2^a ∧ (A.D x).Survives b) =
      2 ^ (∑ i ∈ range a, width A.G (b+i)) -
      2 ^ (∑ i ∈ range (a-1), width A.G (b+i)) :=
  table_exact h.good.marked hg a b ha

theorem residual_group {A : Twist g} (h : A.Base) (k b : ℕ) :
    (rest k b A.observe).shape = width ↥(layer A.G (b+1)) := by
  letI := (h.geometry 0).finite
  exact funext fun j => (width_shift _ _).symm

variable (u : Inputs F e c)
include u

theorem arithmetic : F.Arithmetic := fun χ hχ => (u.base χ hχ).good

theorem comparison : F.Smith e c (1/2) := u.sequences.events (arithmetic u)

theorem joint :
    ∀ᶠ H in atTop, variation (F.sample H).readout (target e) ≤ eta c H / 2 :=
  u.sequences.joint (arithmetic u) u.genus

theorem rare :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b,
      |(mainC (e+2*h)*q (e+2*h)^b - (F.sample H).deepProb h b)
        - second (e+2*h)*q (e+2*h+2)^b| ≤
      (1/2) * eta c H + secondaryError (e+2*h) * q (e+2*h+4)^b :=
  Family.uniform_two u.genus (arithmetic u) (comparison u)

theorem orders :
    ∀ᶠ H in atTop, ∀ h, 0 < h → ∀ b, 0 < (F.sample H).deepProb h b →
      (F.sample H).condTV e h b ≤
        2*((1/2)*eta c H)/(entrance (e+2*h)*q (e+2*h)^b) +
        2*budget (e+2*h)/entrance (e+2*h)*t (e+2*h)^b :=
  Family.uniform_conditional u.genus (arithmetic u) (comparison u)

theorem sharp {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b) :
    Tendsto (fun H => (F.sample H).condTV e h (b H) / t (e+2*h)^(b H))
      atTop (𝓝 (second (e+2*h) / mainC (e+2*h))) ∧
    Tendsto (fun H => (F.sample H).profileTV e h (b H) / t (e+2*h)^(b H))
      atTop (𝓝 (second (e+2*h) / mainC (e+2*h))) :=
  ⟨Family.conditional_sharp u.genus (arithmetic u) (comparison u) hh hb,
    u.sequences.profile (arithmetic u) u.genus hh hb⟩

theorem wide {h b : ℝ → ℕ} (hw : WideWindow e h b) :
    (∀ᶠ H in atTop, 0 < (F.sample H).deepProb (h H) (b H)) ∧
    Tendsto (fun H => (1-dInf*(F.sample H).deepProb (h H) (b H) /
      q (e+2*h H)^(b H+1)) / Q^(h H)) atTop (𝓝 (x^e)) ∧
    ∀ {α : Type} {f : Record → α}, ReadsZero e f →
      Tendsto (fun H => (F.sample H).residualTV (h H) (b H) f / Q^(h H)) atTop
        (𝓝 (leadingWide e)) :=
  ⟨Family.wide_positive u.genus (arithmetic u) (comparison u) hw,
    Family.wide_probability u.genus (arithmetic u) (comparison u) hw,
    fun hf => Family.residual_ratio u.genus (arithmetic u) (comparison u) hw hf⟩

theorem remaining {h : ℕ} (hh : 0 < h) {b : ℝ → ℕ} (hb : Window b) :
    Tendsto (fun H => (F.sample H).delayTV e hh (b H) / t (e+2*h)^(b H)) atTop
      (𝓝 (second (e+2*h) * (q (e+2*h) - q (e+2*h+2)) / mainC (e+2*h))) :=
  Family.delay_sharp u.genus (arithmetic u) (comparison u) hh hb

end Levels.Article
