import Mathlib.ModelTheory.Definability
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Problem stated independently of the proof

This file imports only mathlib. No project-specific notation or results
are needed to state the problem or either literature premise. The three
conclusions are universally quantified, with no assumption about the Hessian,
definability of the curve or prior convergence of directions.
-/

open Set Filter Topology FirstOrder Manifold Bundle
open scoped Classical ContDiff
noncomputable section
namespace Problem

def cube (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, -1 ≤ v i ∧ v i ≤ 1}

set_option genCtorIdx false in
inductive Symbol : ℕ → Type where
  | add : Symbol 2
  | times : Symbol 2
  | scalar (c : ℝ) : Symbol 0
  | restricted {n : ℕ} (f : (Fin n → ℝ) → ℝ) (h : AnalyticOnNhd ℝ f (cube n)) : Symbol n
  | pow (r : ℝ) : Symbol 1

set_option genCtorIdx false in
inductive Relation : ℕ → Type where
  | less : Relation 2

def language : Language := ⟨Symbol, Relation⟩

def evalSymbol : ∀ {n}, Symbol n → (Fin n → ℝ) → ℝ
  | _, .add, v => v 0 + v 1
  | _, .times, v => v 0 * v 1
  | _, .scalar c, _ => c
  | n, .restricted f _, v => if v ∈ cube n then f v else 0
  | _, .pow r, v => if v 0 ≤ 0 then 0 else v 0 ^ r

def evalOrder : ∀ {n}, Relation n → (Fin n → ℝ) → Prop
  | _, .less, v => v 0 < v 1

instance : language.Structure ℝ := ⟨evalSymbol,evalOrder⟩

def Graph {ι : Type} (f : (ι → ℝ) → ℝ) : Prop :=
  (∅ : Set ℝ).Definable language {v : ι ⊕ Unit → ℝ | v (Sum.inr ()) = f (v ∘ Sum.inl)}

/-- O-minimality and polynomial boundedness, with every real parameter named. -/
def Miller : Prop :=
  (∀ S : Set ℝ, (∅ : Set ℝ).Definable₁ language S →
    ∃ J : Finset (Set ℝ), (∀ I ∈ J, Convex ℝ I) ∧ S = ⋃ I ∈ J, I) ∧
  (∀ f : ℝ → ℝ, Graph (fun v : Fin 1 → ℝ => f (v 0)) →
    ∃ N : ℕ, ∀ᶠ t in atTop, |f t| ≤ t ^ N)

abbrev Point (n : ℕ) := Fin (n+1) ⊕ Unit → ℝ

/-- Preparation for one function. A finite cover is chosen first.
Each member can have its own center, exponent, coefficient and unit. -/
def Preparation : Prop :=
  ∀ (n : ℕ) (f : Point n → ℝ), Graph f →
    ∃ C : Finset (Set (Point n)), (∀ v, ∃ S ∈ C, v ∈ S) ∧
      ∀ S ∈ C, (∅ : Set ℝ).Definable language S ∧
        ∃ (θ A : (Fin (n+1) → ℝ) → ℝ) (r : ℝ) (u : Point n → ℝ),
          Graph θ ∧ Graph A ∧ Graph u ∧
          ∀ v ∈ S, v (Sum.inr ()) ≠ θ (v ∘ Sum.inl) ∧
            f v = |v (Sum.inr ()) - θ (v ∘ Sum.inl)| ^ r * A (v ∘ Sum.inl) * u v ∧
            |u v - 1| < 1/2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

universe u
section
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ω M]

abbrev Metric (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ω M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E n) ω (E n) (fun z : M => TangentSpace 𝓘(ℝ,E n) z)

def PositiveGradient (g : Metric n M) (f : M → ℝ) (x : ℝ → M) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t > (0:ℝ),
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E n) x t ∧
    ∀ w : TangentSpace 𝓘(ℝ,E n) (x t),
      g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E n) x t (1:ℝ)) w =
        (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) f (x t) w : ℝ)
end

/-- Nonoscillation at the single omega-limit point. S is constrained only near p. -/
def Nonoscillation : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ω M] (g : Metric n M) (f : M → ℝ)
    (_ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ω f) (x : ℝ → M) (_ : PositiveGradient g f x)
    (p : M) (_ : {z | MapClusterPt z atTop x} = {p}) (S : Set M)
    (_ : ∃ h : M → ℝ, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ω h p ∧ ∀ᶠ z in 𝓝 p, z ∈ S ↔ h z = 0),
    (∀ᶠ t in atTop, x t ∈ S) ∨ (∀ᶠ t in atTop, x t ∉ S)

/-- A single representative neighborhood works for all half-orbits of x inside it. -/
def LocalIntersection : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ω M] (g : Metric n M) (f : M → ℝ)
    (_ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ω f) (x : ℝ → M) (_ : PositiveGradient g f x)
    (p : M) (_ : {z | MapClusterPt z atTop x} = {p}) (S : Set M)
    (_ : ∃ h : M → ℝ, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ω h p ∧ ∀ᶠ z in 𝓝 p, z ∈ S ↔ h z = 0),
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ IsClosed ((↑) ⁻¹' S : Set U) ∧
      (∃ T : ℝ, 0 ≤ T ∧ x '' Ici T ⊆ U) ∧
      ∀ T : ℝ, 0 ≤ T → x '' Ici T ⊆ U →
        x '' Ici T ⊆ S ∨ {t ∈ Ici T | x t ∈ S}.Finite

/-- The negative gradient and an arbitrary definable set germ in an analytic chart. -/
def TheoremOne : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ω M] (g : Metric n M) (f : M → ℝ)
    (_ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ω f) (x : ℝ → M)
    (_ : ∀ t > (0:ℝ), MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E n) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,E n) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E n) x t (1:ℝ)) w =
          -(mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (_ : Tendsto x atTop (𝓝 p)) (e : OpenPartialHomeomorph M (E n))
    (_ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ω M) (_ : p ∈ e.source) (S : Set M)
    (_ : ∃ φ : language.Formula (Fin n), ∀ᶠ z in 𝓝 p, z ∈ S ↔ φ.Realize (fun i => e z i)),
    ∃ T : ℝ, 0 ≤ T ∧ (x '' Ici T ⊆ S ∨ Disjoint (x '' Ici T) S)

def Claim : Prop :=
  Miller → (Miller → Preparation) →
  Nonoscillation.{u} ∧ LocalIntersection.{u} ∧ TheoremOne.{u}

end Problem
end
