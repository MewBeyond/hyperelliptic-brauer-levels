import Levels.Characters
import Levels.Geometric
import Levels.Alternation

noncomputable section

open Finset

namespace Levels

/-- Ambient groups and maps for one torsor under the chosen principal polarization. -/
structure Site (G : Type) [AddCommGroup G] (g : ℕ) where
  Γ : Type
  [gal : Group Γ]
  T : Type
  [pt : AddCommGroup T]
  L : Type
  [geo : AddCommGroup L]
  geometry : Geometry g Γ T L
  B : Type
  [br : AddCommGroup B]
  restrict : B →+ L
  H : Type
  [weil : AddCommGroup H]
  Y : Type
  [pic : AddCommGroup Y]
  edge : restrict.ker →+ Y
  includeG : G →+ H
  includeH : H →+ Y
  ns : Y →+ (Γ → ℤ)
  W : Type
  Hv : W → Type
  [dualLocal : ∀ v, AddCommGroup (Hv v)]
  Yv : W → Type
  [picLocal : ∀ v, AddCommGroup (Yv v)]
  resH : ∀ v, H →+ Hv v
  resY : ∀ v, Y →+ Yv v
  inc : ∀ v, Hv v →+ Yv v
  boundary : ∀ v, ℤ →+ Hv v
  LC : AddSubgroup B
  Adele : Type
  eval : Adele → B →+ Values
  ct : Pairing G

attribute [instance] Site.gal Site.pt Site.geo Site.br Site.weil Site.pic
  Site.dualLocal Site.picLocal

variable {G : Type} [AddCommGroup G] {g : ℕ}

namespace Site

variable (D : Site G g)

def Albanese (z : D.B) : Prop :=
  ∃ h : z ∈ D.restrict.ker, D.edge ⟨z,h⟩ ∈ D.includeH.range

def bracket (n : ℕ) : AddSubgroup D.B := (nsmulAddMonoidHom n).ker

theorem mem_bracket {n : ℕ} {z : D.B} :
    z ∈ D.bracket n ↔ n • z = 0 := Iff.rfl

def Pass (U : AddSubgroup D.B) : Prop :=
  ∃ p : D.Adele, ∀ z ∈ U, D.eval p z = 0

def Survives (b : ℕ) : Prop := D.Pass (D.bracket (2^b))

/-- The global and local parts of the Picard and Hochschild--Serre data.
The local boundary of the generator vanishes in a local origin. -/
structure Picard (x : G) : Prop where
  galois : ∀ z a, D.geometry.torsor a (D.restrict z) = D.restrict z
  nsAdd : ∀ y a b, D.ns y (a*b) = D.ns y a + D.ns y b
  continuous : ∀ y, (Set.range (D.ns y)).Finite
  picExact : ∀ y, D.ns y = 0 → y ∈ D.includeH.range
  globalExact : ∀ u, D.includeH u = 0 → ∃ c : ℤ, u = c • D.includeG x
  localExact : ∀ v u, D.inc v u = 0 → u ∈ (D.boundary v).range
  theta : ∀ v, D.boundary v 1 = 0
  naturality : ∀ v u, D.inc v (D.resH v u) = D.resY v (D.includeH u)
  constant : ∀ v (z : D.restrict.ker), z.val ∈ D.LC → D.resY v (D.edge z) = 0
  inject : Function.Injective D.includeG
  locallyTrivial : ∀ u : D.H, (∀ v, D.resH v u = 0) →
    (∃ k : ℕ, (2^k : ℕ) • u = 0) → u ∈ D.includeG.range

/-- Subgroup reduction only inside the Albanese subgroup. -/
def Creutz : Prop :=
  ∀ U : AddSubgroup D.B, (∀ z ∈ U, D.Albanese z) → ¬ D.Pass U →
    ∃ z ∈ U, z ∈ D.LC ∧ ∀ p, D.eval p z ≠ 0

def Comparison (x : G) : Prop :=
  ∀ (z : D.restrict.ker) (η : G), z.val ∈ D.LC →
    D.includeH (D.includeG η) = D.edge z → ∀ p,
      D.eval p z.val = D.ct x η ∨ D.eval p z.val = -(D.ct x η)

/-- Prescribed-value input from Proposition 30.3, only the existence direction. -/
def Realizes (x : G) : Prop :=
  ∀ b : ℕ, ∃ z ∈ D.bracket (2^b), z ∈ D.LC ∧
    ∀ p, D.eval p z = unitValue (trajectory x b)

end Site

end Levels
