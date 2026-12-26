import SolverSampleShellProfile
import SquareModel

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {μ : ℝ} (M : Profile n μ)

def physical (p : Point) := M.E.f (placed (Jacket.thickness μ) p)
def solid := physical M '' cell M.K
def mark (i : Fin (n+1)) (u z : ℝ) := physical M (M.A.edge i u z)

def wall (i : Fin (n+1)) :=
  {p : Point | ∃ u ∈ UnitRange, ∃ z ∈ UnitRange, p = mark M i u z}

def caps := physical M '' {p | p ∈ cell M.K ∧ (p.2.2 = 0 ∨ p.2.2 = 1)}
def skin (free : Fin (n+1) → Prop) :=
  caps M ∪ {p | ∃ i, free i ∧ p ∈ wall M i}

theorem bilinear (i : Fin (n+1)) (u z : ℝ) :
    mark M i u z = mix3 (mix3 (mark M i 0 0) (mark M i 0 1) z)
      (mix3 (mark M i 1 0) (mark M i 1 1) z) u := by
  unfold mark physical
  rw [← M.E.affine,← M.E.affine,← M.E.affine]
  apply congrArg M.E.f
  simp only [mix3,placed,Corners.edge,Corner.X,Corner.Y,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

variable {D : Set Point}
structure Chart (M : Profile n μ) (D : Set Point) where
  edge : Fin (n+1) → ℝ → ℝ → Point
  f : Point → Point
  cont : ContinuousOn f D
  inj : InjOn f D
  onto : f '' D = solid M
  depth : f '' {p | p ∈ D ∧ (p.2.2 = 0 ∨ p.2.2 = 1)} = caps M
  boundary : ∀ i u z, u ∈ UnitRange → z ∈ UnitRange →
    edge i u z ∈ D ∧ f (edge i u z) = mark M i u z

def chart {k : ℕ} {L : Fin (k+1) → Side} (V : Frame L)
    (eq : D = cell L) (R : Rim L (Fin (n+1)))
    (cyclic : ∀ i j u v z, u ∈ UnitRange → v ∈ UnitRange →
      (R.edge i u z = R.edge j v z ↔ LeafRef.Cyclic i j u v)) :
    Chart M D := by
  subst D
  let S := M.A.rim M.F
  let G := M.F.fan M.A 0
  have c : R.matching S := by
    intro i j u v z a b e
    exact (cyclic _ _ _ _ _ a b).trans ((Square.incidence M.A M.left M.right).trans
      (M.A.edge_contacts M.F a b e).symm)
  let f := R.chart S V G
  have p : Continuous (physical M) :=
    M.E.cont.comp (show Continuous (placed (Jacket.thickness μ)) by unfold placed; fun_prop)
  refine ⟨R.edge,physical M ∘ f,p.comp_continuousOn (R.chart_cont S V G c),
    ?_,?_,?_,?_⟩
  · intro x a y b e
    exact R.chart_injective S V G c a b
      (Panel.same_place M.positive (M.E.injective e))
  · rw [image_comp,show f '' cell L = cell M.K from R.chart_onto S V G c]
    rfl
  · rw [image_comp]
    apply congrArg (Set.image (physical M))
    ext x
    constructor
    · rintro ⟨y,⟨h,k⟩,rfl⟩
      exact ⟨(R.chart_onto S V G c).subset ⟨_,h,rfl⟩,
        by rw [show (f y).2.2 = _ from R.chart_depth S V G c h]; exact k⟩
    rintro ⟨h,k⟩
    obtain ⟨y,a,rfl⟩ := (R.chart_onto S V G c).symm.subset h
    rw [R.chart_depth S V G c a] at k
    exact ⟨y,⟨a,k⟩,rfl⟩
  intro i u z a b
  exact ⟨(R.on i u z a b).1,congrArg (physical M) (R.chart_edge S V G c i a b)⟩

theorem chart_edge {k : ℕ} {L : Fin (k+1) → Side} (V : Frame L)
    (eq : D = cell L) (R : Rim L (Fin (n+1)))
    (cyclic : ∀ i j u v z, u ∈ UnitRange → v ∈ UnitRange →
      (R.edge i u z = R.edge j v z ↔ LeafRef.Cyclic i j u v)) :
    (chart M V eq R cyclic).edge = R.edge := by
  subst D
  rfl

#print axioms chart
end Block
end TriangleTree.Book.Jacket
