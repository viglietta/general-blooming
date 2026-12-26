import SolverSmallArcCode

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

variable {z : (ι → ℝ) → Slots J → ℝ} {x y : (ι → ℝ) → ℝ}
    (h : ∀ a, Poly (fun w => z w a)) (a : Poly x) (b : Poly y)
include h a b

theorem half_test (i : Axis) : Poly (fun w =>
    (Half.parse (fun k => z w (.inl (some (i,k))))).read (x w) (y w)) :=
  ((h (.inl (some (i,none)))).add
    ((h (.inl (some (i,some false)))).mul a)).add
    ((h (.inl (some (i,some true)))).mul b)

theorem window_test :
    Test (fun w => (Stroke.parse (z w)).interval.allows (x w) (y w)) := by
  have f := Test.equal (a.sq.add ((h (.inl none)).mul b.sq)) (b.add b)
  have g := Test.ge (half_test (z:=z) h a b none)
  have j := Test.ge (half_test (z:=z) h a b (some false))
  have k := Test.lt Poly.zero (half_test (z:=z) h a b (some true))
  exact f.both (g.both (j.both k))

theorem pose_test (i : J) :
    VectorPoly (fun w => (Stroke.parse (z w)).atPair (x w) (y w) i) := by
  intro l
  simp only [coeff,Stroke.parse,coords]
  exact ((h (.inr (none,i,l))).add (a.mul (h (.inr (some false,i,l))))).add
    (b.mul (h (.inr (some true,i,l))))

#print axioms window_test
#print axioms pose_test

end SweepTest
end TriangleTree.SmallTest
