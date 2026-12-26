import SolverFanBallBlock

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {μ : ℝ} {M : Profile n μ} {D : Set Point} (A : Chart M D)

def band (i : Fin (n+1)) : Set Point :=
  {p | ∃ u ∈ UnitRange, ∃ z ∈ UnitRange, p = A.edge i u z}

def includeSides (free : Fin (n+1) → Prop) : Set Point :=
  {p | p ∈ D ∧ (p.2.2 = 0 ∨ p.2.2 = 1)} ∪ {p | ∃ i, free i ∧ p ∈ band A i}

theorem edge_image (i : Fin (n+1)) : A.f '' band A i = wall M i := by
  ext p
  constructor
  · rintro ⟨_,⟨u,a,z,b,rfl⟩,rfl⟩
    exact ⟨u,a,z,b,(A.boundary i u z a b).2⟩
  rintro ⟨u,a,z,b,rfl⟩
  exact ⟨_,⟨u,a,z,b,rfl⟩,(A.boundary i u z a b).2⟩

theorem image (free : Fin (n+1) → Prop) :
    A.f '' includeSides A free = skin M free := by
  rw [includeSides,image_union,A.depth,skin]
  congr 1
  ext p
  constructor
  · rintro ⟨x,⟨i,k,a⟩,rfl⟩
    exact ⟨i,k,(edge_image A i).subset ⟨_,a,rfl⟩⟩
  rintro ⟨i,k,a⟩
  obtain ⟨x,b,rfl⟩ := (edge_image A i).symm.subset a
  exact ⟨x,⟨i,k,b⟩,rfl⟩

theorem wall_eq (M : Profile n μ) (i : Fin (n+1)) :
    wall M i = physical M '' {p | p ∈ cell M.K ∧ (M.K i).slack p.1 p.2.1 p.2.2 = 0} := by
  ext p
  constructor
  · rintro ⟨u,a,z,b,rfl⟩
    refine ⟨M.A.edge i u z,?_,rfl⟩
    exact (M.F.edge_exact (M.A.l i) (M.A.r i) (M.A.distinct i) b).mpr ⟨u,a,rfl,rfl⟩
  rintro ⟨q,⟨a,b⟩,rfl⟩
  obtain ⟨u,w,x,y⟩ := (M.F.edge_exact (M.A.l i) (M.A.r i) (M.A.distinct i)
    (show q.2.2 ∈ UnitRange from a.1) (x:=q.1) (y:=q.2.1)).mp ⟨a,b⟩
  exact ⟨u,w,q.2.2,a.1,congrArg (physical M) (Prod.ext x (Prod.ext y rfl))⟩

#print axioms image
#print axioms wall_eq
end Block
end TriangleTree.Book.Jacket
