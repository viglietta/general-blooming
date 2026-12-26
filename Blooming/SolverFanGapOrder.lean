import SolverFanBallCycle
import SolverSampleClipStrict

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open Clear.Order
namespace Polygon
variable {n : ℕ} (Q : Polygon n) {i j k : Fin (n+1)}

theorem consecutive (p : j.val = i.val+1) : j = i+1 := by
  have t : i ≠ Fin.last n := by
    intro h
    rw [h,Fin.val_last] at p
    omega
  apply Fin.ext
  rw [Fin.val_add_one,ite_eq_right t,p]

theorem adjacent (p : j.val = i.val+1) (u : k ≠ i) (v : k ≠ j) :
    0 < Q.sign * det (Q.X i) (Q.X j) (Q.X k) := by
  have d : i ≠ j := by intro h; subst j; omega
  have l := Q.oriented i (Q.feasible k)
  rw [← consecutive p] at l
  exact lt_of_le_of_ne l (mul_ne_zero Q.sign_ne (Q.distinct d v.symm u.symm)).symm

def projected (i : Fin (n+1)) : Point :=
  ((Q.X i).1,-Q.sign * (Q.X i).2.1,0)

theorem projected_det (i j k : Fin (n+1)) :
    turn .left Q.projected i j (Q.projected k) =
      -Q.sign * det (Q.X i) (Q.X j) (Q.X k) := by
  simp only [Clear.Order.turn,FanSample.Deck.det,projected,SaddleKin.Side.base,Attach.projected,
    SaddleKin.cross,SaddleKin.sub,SaddleKin.point,det]
  ring

theorem strict_order (a : i < j) (b : j < k) :
    0 < Q.sign * det (Q.X i) (Q.X j) (Q.X k) := by
  have h : Edges .left Q.projected := by
    intro i j k q x y
    rw [projected_det,neg_mul,neg_lt_zero]
    exact Q.adjacent q x y
  have t := Clear.Order.all _ _ h _ _ _ a b
  rwa [projected_det,neg_mul,neg_lt_zero] at t

#print axioms strict_order
end Polygon
end Fill
end TriangleTree.Book.Jacket
