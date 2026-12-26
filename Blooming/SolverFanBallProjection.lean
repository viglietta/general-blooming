import SolverFanBallLine
import SolverFanBallBlend

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Block
variable {n : ℕ} {μ z u : ℝ} (M : Profile n μ) (i : Fin (n+1))

def side := {p ∈ cell M.K | (M.K i).slack p.1 p.2.1 p.2.2 = 0}

def project (P : Point) : Point :=
  ((M.K (M.A.left i)).slack P.1 P.2.1 P.2.2,P.2.2,0)

def span (z : ℝ) :=
  (M.K (M.A.left i)).slack ((M.A.r i).X z) ((M.A.r i).Y z) z

theorem side_convex : Convex ℝ (side M i) := by
  intro x a y b u v hu hv e
  refine ⟨cell_convex _ a.1 b.1 hu hv e,?_⟩
  have l : (M.K i).slack x.1 x.2.1 x.2.2 = 0 := a.2
  have r : (M.K i).slack y.1 y.2.1 y.2.2 = 0 := b.2
  change (M.K i).slack (u*x.1+v*y.1) (u*x.2.1+v*y.2.1) (u*x.2.2+v*y.2.2) = 0
  unfold Side.slack at l r ⊢
  linear_combination u*l+v*r-(M.K i).h*e

theorem along (p : u ∈ UnitRange) (h : z ∈ UnitRange) : M.A.edge i u z ∈ side M i :=
  M.A.edge_on M.F i p h

theorem parameter {x : Point} (a : x ∈ side M i) :
    ∃ u ∈ UnitRange, ∃ z ∈ UnitRange, x = M.A.edge i u z := by
  obtain ⟨u,w,p,q⟩ := (M.F.edge_exact (M.A.l i) (M.A.r i) (M.A.distinct i)
    (show x.2.2 ∈ UnitRange from a.1.1) (x:=x.1) (y:=x.2.1)).mp a
  exact ⟨u,w,x.2.2,a.1.1,Prod.ext p (Prod.ext q rfl)⟩

theorem project_blend : Fill.Blend (project M i) := by
  intro a b e x y
  let L := M.K (M.A.left i)
  apply Prod.ext
  · change L.slack (a*x.1+b*y.1) (a*x.2.1+b*y.2.1) (a*x.2.2+b*y.2.2) =
      a*L.slack x.1 x.2.1 x.2.2 + b*L.slack y.1 y.2.1 y.2.2
    unfold Side.slack
    linear_combination -L.h*e
  exact Prod.ext rfl (show (0:ℝ) = a*0+b*0 by ring)

theorem span_pos (h : z ∈ UnitRange) : 0 < span M i z := by
  have p := (M.F.transported (M.A.r i) h).2.2 (M.A.left i)
    (M.A.l i).different (M.A.distinct i).symm
  unfold span
  linarith only [p,M.F.small.1]

theorem span_formula (z : ℝ) :
    span M i z = (1-z)*span M i 0 + z*span M i 1 := by
  unfold span Side.slack Corner.X Corner.Y
  ring

theorem projected (u : ℝ) (h : z ∈ UnitRange) :
    project M i (M.A.edge i u z) = (u*span M i z,z,0) := by
  refine Prod.ext ?_ rfl
  have p := (M.F.transported (M.A.l i) h).2.1
  change (M.K (M.A.left i)).slack (M.A.edge i u z).1 (M.A.edge i u z).2.1 z = _
  rw [M.A.edge_slack,p,mul_zero,zero_add]
  rfl

theorem project_inj : InjOn (project M i) (side M i) := by
  intro x a y b e
  obtain ⟨u,_,z,h,rfl⟩ := parameter M i a
  obtain ⟨v,_,w,k,rfl⟩ := parameter M i b
  rw [projected M i u h,projected M i v k] at e
  have r : z = w := congrArg (fun p => p.2.1) e
  subst w
  rw [mul_right_cancel₀ (span_pos M i h).ne' (congrArg Prod.fst e : u*_ = v*_)]

#print axioms project_inj
end Block
end TriangleTree.Book.Jacket
