import SolverSampleShellInterface
import SolverFanBallSkin

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Joint
variable {n m : ℕ} {A : Profile n μ} {C : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)}
  {E G : Placement} {J : Side}

theorem contact (g : Joint A.E C.E (A.K i) (C.K j) μ φ b) :
    Block.solid A ∩ Block.solid C ⊆ Block.wall A i := by
  rw [Block.wall_eq]
  rintro _ ⟨⟨X,p,rfl⟩,⟨Y,q,e⟩⟩
  have h := g.cell_meet (P:=X) (Q:=Y) (p.2 i) (q.2 j) e.symm
  exact ⟨X,⟨p,h.1⟩,rfl⟩

def along (H : Side) (P : Point) := H.a*P.2.1-H.b*P.1

theorem metric (H : Side) (P Q : Point) :
    sqDist P Q = (line H P - line H Q)^2 + (along H P - along H Q)^2 +
      (P.2.2-Q.2.2)^2 := by
  simp only [sqDist,line,excess,along]
  linear_combination -((P.1-Q.1)^2+(P.2.1-Q.2.1)^2)*H.unit

theorem read (H : Side) (P Q : Point)
    (x : line H P = line H Q) (z : P.2.2 = Q.2.2) (l : along H P = along H Q) :
    P = Q := by
  have e := metric H P Q
  rw [x,l,z,sub_self,sub_self,sub_self] at e
  norm_num at e
  unfold sqDist at e
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

theorem coincide (H : Side) (P Q U V : Point)
    (x : line H P = line H Q) (z : P.2.2 = Q.2.2)
    (a : sqDist P U = sqDist Q U) (c : sqDist P V = sqDist Q V)
    (n : along H V - along H U ≠ 0) : P = Q := by
  refine read H _ _ x z ?_
  rw [metric H,metric H,x,z] at a c
  apply mul_right_cancel₀ n
  linarith only [a,c]

theorem reverse_leaf (φ u v : ℝ) :
    inLeaf φ (inLeaf φ u v).1 (inLeaf φ u v).2 = (u,v) := by
  simp only [inLeaf]
  exact Prod.ext (by linear_combination u*Real.sin_sq_add_cos_sq φ)
    (by linear_combination v*Real.sin_sq_add_cos_sq φ)

theorem cell_pair (g : Joint E G H J μ φ b)
    (w : H.slack P.1 P.2.1 P.2.2 = 0)
    (x : J.slack Q.1 Q.2.1 Q.2.2 = 0) (u : P.2.2 = Q.2.2) :
    plane b H (placed (thickness μ) P) =
      inLeaf φ (plane b J (placed (thickness μ) Q)).1
        (plane b J (placed (thickness μ) Q)).2 := by
  rw [at_facet g.root _ w,at_facet g.leaf _ x,u]
  exact (miter_slice g.angle.aligned (sign b * Q.2.2)).symm

#print axioms contact
#print axioms coincide
#print axioms cell_pair
end Joint
end TriangleTree.Book.Jacket
