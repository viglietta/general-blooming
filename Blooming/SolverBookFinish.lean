import SolverSampleSides
import SolverBookBinding
import SolverBookCone

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount
open Attach Crossing FanSample FanSample.Junction
open scoped Classical
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 512
variable {n i : ℕ} {E : Type} [Fintype E] {r : ℝ} {p o : V}
    (G : Incidence E n) (S : Space r n) (d : Side)

theorem end_plane (h : i < n) (P : Surface (track G S d) d r i p) :
    Front.depth r (image G S d i (flat d r i (value (track G S d) r i)) p) = 0 := by
  have e := (trace G S d h P (Front.flat d (rail G S d h))).depth
  rw [Front.flat,ends_flat (one_pos.trans_le (valid G S d h).norm.1),mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_pos S.pos 3).ne'

section
open FreeNet FreeNet.Distributed Comparisons Comparisons.Wing
variable {k : ℕ} {I : SingleCut.Instance k} {δ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3)
    {P Q : V}

theorem row_cone (i : A I) (p : (rowChart S T w i).contains P) (x : ℝ) :
    Cone .left (footL I S) (leftAt S i x P) :=
  blade_cone (rows I) S .left (orderL I i).isLt (rowSurface S T w i p) x

theorem col_cone (j : B I) (q : (colChart S T w j).contains Q) (x : ℝ) :
    Cone .right (footR I T) (rightAt T j x Q) :=
  blade_cone (cols I) T .right (orderR I j).isLt (colSurface S T w j q) x

theorem row_plane (i : A I) (p : (rowChart S T w i).contains P) :
    Front.depth r (leftAt S i (stopL S i) P) = 0 :=
  end_plane (rows I) S .left (orderL I i).isLt (rowSurface S T w i p)

theorem col_plane (j : B I) (q : (colChart S T w j).contains Q) :
    Front.depth r (rightAt T j (stopR T j) Q) = 0 :=
  end_plane (cols I) T .right (orderR I j).isLt (colSurface S T w j q)

#print axioms row_plane
#print axioms col_plane
end
end TriangleTree.Book.Clear
