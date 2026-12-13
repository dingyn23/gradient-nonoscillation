import Problem
import Statement

/-!
The problem is compiled before this file and does not import the proposed proof.
Here we compare the two real languages symbol by symbol, prove equivalence of
the premises, and supply a proof at the type specified by Problem.Claim.
-/

open Set Filter Topology FirstOrder Manifold
open scoped Classical ContDiff
noncomputable section
namespace Answer

theorem cube_eq (n : ℕ) :
    Problem.cube n = Metric.closedBall (0 : Fin n → ℝ) 1 := by
  ext v
  simp only [Problem.cube,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs,abs_le]

def toMainSymbol : ∀ {n}, Problem.Symbol n → Moussu.RealFO.Op n
  | _, .add => .add
  | _, .times => .mul
  | _, .scalar c => .param c
  | n, .restricted f h => .box f (by rw [← cube_eq n]; exact h)
  | _, .pow r => .power r

def fromMainSymbol : ∀ {n}, Moussu.RealFO.Op n → Problem.Symbol n
  | _, .add => .add
  | _, .mul => .times
  | _, .param c => .scalar c
  | n, .box f h => .restricted f (by rw [cube_eq n]; exact h)
  | _, .power r => .pow r

def toMainOrder : ∀ {n}, Problem.Relation n → Moussu.RealFO.Rel n
  | _, .less => .lt

def fromMainOrder : ∀ {n}, Moussu.RealFO.Rel n → Problem.Relation n
  | _, .lt => .less

def toMain : Problem.language →ᴸ Moussu.RealFO.lang :=
  ⟨@toMainSymbol,@toMainOrder⟩

def fromMain : Moussu.RealFO.lang →ᴸ Problem.language :=
  ⟨@fromMainSymbol,@fromMainOrder⟩

theorem toMain_eval {n} (f : Problem.Symbol n) (x : Fin n → ℝ) :
    Moussu.RealFO.interpret (toMainSymbol f) x = Problem.evalSymbol f x := by
  cases f with
  | restricted f h =>
    simp only [toMainSymbol,Moussu.RealFO.interpret,Problem.evalSymbol,cube_eq]
  | pow r =>
    simp only [toMainSymbol,Moussu.RealFO.interpret,Problem.evalSymbol,
      ← not_lt,ite_not]
  | _ => rfl

instance : toMain.IsExpansionOn ℝ where
  map_onFunction f x := toMain_eval f x
  map_onRelation := by
    intro n r x
    change Problem.Relation n at r
    cases r
    rfl

instance : fromMain.IsExpansionOn ℝ where
  map_onFunction := by
    intro n f x
    change Moussu.RealFO.Op n at f
    have h : toMainSymbol (fromMainSymbol f) = f := by cases f <;> rfl
    exact (toMain_eval (fromMainSymbol f) x).symm.trans (congrArg
      (fun op => Moussu.RealFO.interpret op x) h)
  map_onRelation := by
    intro n r x
    change Moussu.RealFO.Rel n at r
    cases r
    rfl

theorem defines {ι : Type} (s : Set (ι → ℝ)) :
    (∅ : Set ℝ).Definable Problem.language s ↔ Moussu.RealFO.Defined s := by
  rw [Moussu.RealFO.Defined,Set.empty_definable_iff,Set.empty_definable_iff]
  constructor
  · rintro ⟨φ,rfl⟩
    exact ⟨toMain.onFormula φ,(toMain.setOfPred_realize_onFormula φ).symm⟩
  · rintro ⟨φ,rfl⟩
    exact ⟨fromMain.onFormula φ,(fromMain.setOfPred_realize_onFormula φ).symm⟩

theorem graph {ι : Type} (f : (ι → ℝ) → ℝ) :
    Problem.Graph f ↔ Moussu.RealFO.Graph f := by
  rw [Problem.Graph,Moussu.RealFO.Graph,defines]
  have hs : {z : ι ⊕ Unit → ℝ | z (Sum.inr ()) = f (z ∘ Sum.inl)} =
      {z : ι ⊕ Unit → ℝ | f (z ∘ Sum.inl) = z (Sum.inr ())} := by
    ext z
    exact eq_comm
  rw [hs]

theorem miller_iff : Problem.Miller ↔ Statement.Miller := by
  constructor
  · exact fun h => ⟨fun S hs => h.1 S ((defines {x : Fin 1 → ℝ | x 0 ∈ S}).mpr hs),
      fun f hf => h.2 f ((graph _).mpr hf)⟩
  · exact fun h => ⟨fun S hs => h.1 S ((defines {x : Fin 1 → ℝ | x 0 ∈ S}).mp hs),
      fun f hf => h.2 f ((graph _).mp hf)⟩

theorem preparation_iff : Problem.Preparation ↔ Statement.Preparation := by
  constructor
  · intro h n f hf
    obtain ⟨C,hcover,hC⟩ := h n f ((graph f).mpr hf)
    have data := fun s : ↥C => (hC s.1 s.2).2
    choose θ A e u hu using data
    let σ := (Fintype.equivFin ↥C).symm
    refine ⟨Fintype.card ↥C,fun i => (σ i).1,θ ∘ σ,A ∘ σ,e ∘ σ,u ∘ σ,
      fun i => (defines _).mp (hC _ (σ i).2).1,?_,
      fun i => (graph _).mp (hu (σ i)).1,fun i => (graph _).mp (hu (σ i)).2.1,
      fun i => (graph _).mp (hu (σ i)).2.2.1,?_⟩
    · intro z
      obtain ⟨S,hS,hz⟩ := hcover z
      obtain ⟨i,hi⟩ := σ.surjective ⟨S,hS⟩
      refine ⟨i,?_⟩
      change z ∈ (σ i).1
      rw [hi]
      exact hz
    · intro i z hz
      obtain ⟨hne,heq,he⟩ := (hu (σ i)).2.2.2 z hz
      exact ⟨hne,he,heq⟩
  · intro h n f hf
    obtain ⟨m,P,θ,A,e,u,hP,hcover,hθ,hA,hu,he⟩ := h n f ((graph f).mp hf)
    refine ⟨Finset.univ.image P,?_,?_⟩
    · intro z
      obtain ⟨i,hi⟩ := hcover z
      exact ⟨P i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
    · intro S hS
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
      refine ⟨(defines _).mpr (hP i),θ i,A i,e i,u i,(graph _).mpr (hθ i),
        (graph _).mpr (hA i),(graph _).mpr (hu i),?_⟩
      intro z hz
      obtain ⟨hne,hunit,heq⟩ := he i z hz
      exact ⟨hne,heq,hunit⟩

universe u

theorem solution : Problem.Claim.{u} := by
  intro hm hp
  have h₁ := miller_iff.mp hm
  have h₂ : Statement.Miller → Statement.Preparation :=
    fun h => preparation_iff.mp (hp (miller_iff.mpr h))
  refine ⟨?_,?_,?_⟩
  · intro n M _ _ _ _ g f hf x hx p ho S hS
    obtain ⟨T,_,h⟩ := Statement.moussu h₁ h₂ g f hf x hx.1 hx.2 p ho S hS
    exact h.imp (fun h => eventually_atTop.mpr ⟨T,h⟩)
      (fun h => eventually_atTop.mpr ⟨T,h⟩)
  · intro n M _ _ _ _ g f hf x hx p ho S hS
    exact Statement.representative h₁ h₂ g f hf x hx.1 hx.2 p ho S hS
  · intro n M _ _ _ g f hf x hx p ht e he he' S hS
    obtain ⟨φ,hφ⟩ := hS
    refine Statement.theorem_one h₁ h₂ g f hf x ((eventually_gt_atTop 0).mono hx)
      p ht e he he' S ⟨toMain.onFormula φ,?_⟩
    filter_upwards [hφ] with z hz
    exact hz.trans (toMain.realize_onFormula φ).symm

#print axioms defines
#print axioms miller_iff
#print axioms preparation_iff
#print axioms solution

end Answer
end
