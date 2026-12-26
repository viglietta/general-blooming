import SquareModel
import SolverFanBallFold

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Exchange
open Square (rim arc basis edge exact_box)

def swap : Equiv.Perm (Fin 2) :=
  ⟨fun j => j+1,fun j => j-1,fun _ => add_sub_cancel_right ..,
    fun _ => sub_add_cancel ..⟩

def original := rim (n:=1) (by decide)

def other : Rim Square.L (Fin 2) where
  edge i := original.edge (swap i)
  cont i := original.cont (swap i)
  depth i := original.depth (swap i)
  on i := original.on (swap i)
  full p h := by
    obtain ⟨i,u,a,b⟩ := original.full p h
    exact ⟨swap.symm i,u,a,by rw [swap.apply_symm_apply]; exact b⟩

theorem matching : original.matching other := by
  intro i j u v z a b _
  change edge i u z = edge j v z ↔ edge (swap i) u z = edge (swap j) v z
  rw [Square.edge_eq (n:=1) (by decide) a b,Square.edge_eq (n:=1) (by decide) a b]
  have t (i : Fin 2) : swap i + 1 = swap (i+1) := rfl
  simp only [LeafRef.Cyclic,t,swap.injective.eq_iff]

def map := original.chart other basis basis

theorem cont : ContinuousOn map box3 := by
  rw [exact_box]
  exact original.chart_cont _ _ _ matching

theorem inj : InjOn map box3 := by
  rw [exact_box]
  exact original.chart_injective _ _ _ matching

theorem onto : map '' box3 = box3 := by
  rw [exact_box]
  exact original.chart_onto _ _ _ matching

theorem in_box {p : Point} (h : p ∈ box3) : map p ∈ box3 :=
  onto.subset ⟨_,h,rfl⟩

theorem depth {p : Point} (h : p ∈ box3) : (map p).2.2 = p.2.2 :=
  original.chart_depth _ _ _ matching (exact_box ▸ h)

private theorem one (x z : ℝ) : original.edge 1 x z = (x,1,z) := by
  change Square.edge (1:Fin 2) x z = _
  norm_num [Square.edge]

private theorem zero (x z : ℝ) : original.edge 0 x z = arc (3*x) z := by
  change Square.edge (0:Fin 2) x z = _
  simp [Square.edge]

theorem upper {x z : ℝ} (u : x ∈ UnitRange) (p : z ∈ UnitRange) :
    map (x,1,z) = arc (3*x) z := by
  rw [← one,← zero]
  exact original.chart_edge _ _ _ matching 1 u p

theorem lower {x z : ℝ} (u : x ∈ UnitRange) (p : z ∈ UnitRange) :
    map (arc (3*x) z) = (x,1,z) := by
  rw [← zero,← one]
  exact original.chart_edge _ _ _ matching 0 u p

#print axioms upper
#print axioms lower
end Exchange
end TriangleTree.Book.Jacket
