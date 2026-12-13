import MoussuProof

/-!
# Statements for review

This file imports the edition with no local axioms. Its two mathematical
premises concern definable sets and functions on real tuples only.
The conclusions below display the trajectory, the actual metric, the
gradient equation, and the test with their quantifiers expanded.
-/

open Set Filter Topology Manifold Bundle
open scoped ContDiff
noncomputable section
namespace Statement
open Moussu.RealFO

/-- Miller's two properties. -/
def Miller : Prop :=
  (∀ S : Set ℝ, (∅ : Set ℝ).Definable₁ lang S →
    ∃ J : Finset (Set ℝ), (∀ I ∈ J, Convex ℝ I) ∧ S = ⋃ I ∈ J, I) ∧
  (∀ f : ℝ → ℝ, Graph (fun x : Fin 1 → ℝ => f (x 0)) →
    ∃ n : ℕ, ∀ᶠ t in atTop, |f t| ≤ t ^ n)

/-- The one-function preparation conclusion for this structure. -/
def Preparation : Prop :=
  ∀ (n : ℕ) (f : (Fin (n+1) ⊕ Unit → ℝ) → ℝ), Graph f →
    ∃ (m : ℕ) (P : Fin m → Set (Fin (n+1) ⊕ Unit → ℝ))
      (θ A : Fin m → (Fin (n+1) → ℝ) → ℝ) (e : Fin m → ℝ)
      (u : Fin m → (Fin (n+1) ⊕ Unit → ℝ) → ℝ),
      (∀ i, (∅ : Set ℝ).Definable lang (P i)) ∧ (∀ z, ∃ i, z ∈ P i) ∧
      (∀ i, Graph (θ i)) ∧ (∀ i, Graph (A i)) ∧ (∀ i, Graph (u i)) ∧
      ∀ i z, z ∈ P i →
        z (Sum.inr ()) ≠ θ i (z ∘ Sum.inl) ∧ |u i z - 1| < 1/2 ∧
        f z = |z (Sum.inr ()) - θ i (z ∘ Sum.inl)| ^ e i * A i (z ∘ Sum.inl) * u i z

theorem miller_statement :
    Miller = (Moussu.RealFO.OMinimal ∧ Moussu.RealFO.PolynomiallyBounded) := rfl

theorem preparation_statement : Preparation = Moussu.RealFO.ExactPreparation := rfl

/-- Positive Riemannian gradient, arbitrary finite dimension, singleton
omega-limit, analytic hypersurface germ. The equation for S is local at p. -/
theorem moussu (hm : Miller) (hp : Miller → Preparation)
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω
      (EuclideanSpace ℝ (Fin n)) (fun z : M => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) z))
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω f)
    (x : ℝ → M) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t > (0:ℝ), MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t (1:ℝ)) w =
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (ho : {z | MapClusterPt z atTop x} = {p})
    (S : Set M) (hS : ∃ h : M → ℝ,
      ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω h p ∧
      ∀ᶠ z in 𝓝 p, z ∈ S ↔ h z = 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ((∀ t ≥ T, x t ∈ S) ∨ (∀ t ≥ T, x t ∉ S)) := by
  have hLit : Moussu.Literature.Inputs := ⟨hm,fun ha hb => hp ⟨ha,hb⟩⟩
  obtain ⟨T,hT,h⟩ := Moussu.ManifoldFlow.hypersurface_germ (g := g) hf hc hx ho (S := S) hS
  refine ⟨T,hT,?_⟩
  rcases h with h|h
  · exact Or.inl (fun t ht => h ⟨t,ht,rfl⟩)
  · right
    intro t ht hmem
    have he : x t ∈ x '' Ici T := ⟨t,ht,rfl⟩
    exact Set.disjoint_left.mp h he hmem

/-- If the tested analytic set is closed and has a local equation at
each of its own points, we get the all-times dichotomy. -/
theorem all_or_finite (hm : Miller) (hp : Miller → Preparation)
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω
      (EuclideanSpace ℝ (Fin n)) (fun z : M => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) z))
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω f)
    (x : ℝ → M) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t > (0:ℝ), MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t (1:ℝ)) w =
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (ho : {z | MapClusterPt z atTop x} = {p})
    (S : Set M) (hcl : IsClosed S) (hs : ∀ q ∈ S, ∃ h : M → ℝ,
      ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω h q ∧
      ∀ᶠ z in 𝓝 q, z ∈ S ↔ h z = 0) :
    (∀ t ≥ (0:ℝ), x t ∈ S) ∨ {t ∈ Ici (0:ℝ) | x t ∈ S}.Finite := by
  have hLit : Moussu.Literature.Inputs := ⟨hm,fun ha hb => hp ⟨ha,hb⟩⟩
  exact (Moussu.ManifoldFlow.all_or_finite_closed (g := g) hf hc hx ho hcl hs).imp_left
    (fun h t ht => h ⟨t,ht,rfl⟩)

/-- The stronger conclusion for a first-order formula on any analytic chart. -/
theorem formula (hm : Miller) (hp : Miller → Preparation)
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω
      (EuclideanSpace ℝ (Fin n)) (fun z : M => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) z))
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω f)
    (x : ℝ → M) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t > (0:ℝ), MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t (1:ℝ)) w =
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (ho : {z | MapClusterPt z atTop x} = {p})
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M)
    (hchart : p ∈ e.source) (φ : lang.Formula (Fin n)) :
    (∀ᶠ t in atTop, φ.Realize (fun i => e (x t) i)) ∨
      (∀ᶠ t in atTop, ¬ φ.Realize (fun i => e (x t) i)) := by
  have hLit : Moussu.Literature.Inputs := ⟨hm,fun ha hb => hp ⟨ha,hb⟩⟩
  apply Moussu.ManifoldFlow.first_order (g := g) hf _ _ he hchart φ
  · exact (eventually_gt_atTop 0).mono hx
  · exact Moussu.ManifoldFlow.limit_of_singleton n hc ho

/-- Negative gradient in analytic coordinates with only local hypotheses. -/
theorem analytic_sign (hm : Miller) (hp : Miller → Preparation)
    (n : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n))
    (f H : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ v w, g z v w = g z w v)
    (hpos : ∀ᶠ z in 𝓝 p, ∀ v, v ≠ 0 → 0 < g z v v)
    (hode : ∀ᶠ t in atTop, ∃ v, HasDerivAt x v t ∧
      ∀ w, g (x t) v w = -fderiv ℝ f (x t) w)
    (ht : Tendsto x atTop (𝓝 p)) (hH : AnalyticAt ℝ H p) :
    (∀ᶠ t in atTop, H (x t) = 0) ∨ (∀ᶠ t in atTop, 0 < H (x t)) ∨
      (∀ᶠ t in atTop, H (x t) < 0) :=
  Moussu.conditional_strong_gradient hm (fun ha hb => hp ⟨ha,hb⟩)
    n x p f g ⟨hf,hg,hs,hpos,hode,ht⟩ H hH

/-- Theorem 1 of the manuscript. The negative gradient equation is needed
only on a tail. The definable germ can be given in any analytic chart. -/
theorem theorem_one (hm : Miller) (hp : Miller → Preparation)
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω
      (EuclideanSpace ℝ (Fin n)) (fun z : M => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) z))
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω f)
    (x : ℝ → M)
    (hx : ∀ᶠ t in atTop, MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t (1:ℝ)) w =
        -(mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (ht : Tendsto x atTop (𝓝 p))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M)
    (hchart : p ∈ e.source) (S : Set M)
    (hs : ∃ φ : lang.Formula (Fin n), ∀ᶠ z in 𝓝 p, z ∈ S ↔ φ.Realize (fun i => e z i)) :
    ∃ T : ℝ, 0 ≤ T ∧ (x '' Ici T ⊆ S ∨ Disjoint (x '' Ici T) S) := by
  have hLit : Moussu.Literature.Inputs := ⟨hm,fun ha hb => hp ⟨ha,hb⟩⟩
  obtain ⟨φ,hφ⟩ := hs
  have hneg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ω (fun a : ℝ => -a) := contDiff_neg.contMDiff
  have hf' : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω (-f) := hneg.comp hf
  refine Moussu.ManifoldFlow.first_order_set_germ (g := g) (f := -f) hf' ?_ ht he hchart φ hφ
  filter_upwards [hx] with t h
  refine ⟨h.1,fun w => ?_⟩
  rw [h.2 w,mfderiv_neg]
  rfl

/-- The local all-or-finite version. One neighborhood works for every
positive half-orbit lying entirely in that neighborhood. -/
theorem representative (hm : Miller) (hp : Miller → Preparation)
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ω
      (EuclideanSpace ℝ (Fin n)) (fun z : M => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) z))
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω f)
    (x : ℝ → M) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t > (0:ℝ), MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t ∧
      ∀ w : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (x t),
        g.inner (x t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) x t (1:ℝ)) w =
        (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) f (x t) w : ℝ))
    (p : M) (ho : {z | MapClusterPt z atTop x} = {p})
    (S : Set M) (hS : ∃ h : M → ℝ,
      ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ω h p ∧
      ∀ᶠ z in 𝓝 p, z ∈ S ↔ h z = 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ IsClosed ((↑) ⁻¹' S : Set U) ∧
      (∃ T : ℝ, 0 ≤ T ∧ x '' Ici T ⊆ U) ∧
      ∀ T : ℝ, 0 ≤ T → x '' Ici T ⊆ U →
        x '' Ici T ⊆ S ∨ {t ∈ Ici T | x t ∈ S}.Finite := by
  have hLit : Moussu.Literature.Inputs := ⟨hm,fun ha hb => hp ⟨ha,hb⟩⟩
  exact Moussu.ManifoldFlow.hypersurface_representative (g := g) hf hc hx ho hS

#print axioms representative
#print axioms theorem_one
#print axioms moussu
#print axioms all_or_finite
#print axioms formula
#print axioms analytic_sign
end Statement
end
