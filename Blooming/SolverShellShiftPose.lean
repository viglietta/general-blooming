import SolverShellShiftStation
import SolverShellShiftVector

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.RailData
open Complexity SaddleKin
set_option maxHeartbeats 350000
variable {X : Type} {s : X → Word} {r q : X → ℝ}
  {R : ∀ x, Rail (r x)} {p : X → SaddlePolygon.Point}

theorem axis (a : RailData s R) (d : Side) :
    VectorData s (fun x => Front.axis d (R x)) := by
  have h := (a.radius.pow 10).mul ((Scalar.one s).sub a.slope)
  cases d
  · exact ⟨a.slope.neg,(Scalar.one s).neg,h⟩
  · exact ⟨Scalar.one s,a.slope,h⟩

theorem tilt (a : RailData s R) :
    Scalar s (fun x => Front.tilt (R x)) :=
  ((Scalar.numeral s 2).mul (a.radius.pow 20)).mul a.idx

theorem coefficient (a : RailData s R) :
    Scalar s (fun x => alpha (Front.tilt (R x)) (r x ^ 10) (R x).A) := by
  have e := a.tilt.mul (a.radius.pow 10)
  exact (((Scalar.one s).sub e).mul a.slope).add e

theorem rate (a : RailData s R) (d : Side) :
    Scalar s (fun x => Front.rate d (R x)) := by
  have k := a.radius.pow 10
  have z := ((k.mul ((Scalar.one s).add a.coefficient)).add a.tilt).div
    ((Scalar.one s).sub (a.tilt.mul k))
  cases d
  · exact z
  · exact z.neg

theorem flat (a : RailData s R) (d : Side) :
    Scalar s (fun x => Front.flat d (R x)) :=
  (a.axis d).flatten (a.rate d)

theorem hinge (a : RailData s R) (d : Side) :
    VectorData s (fun x => Front.hinge d (R x) 0) := by
  have u := Scalar.zero s
  have l := a.offset.add (a.slope.mul u)
  have m := (Scalar.one s).div (a.radius.pow 3)
  have k := a.radius.pow 10
  cases d
  · exact ⟨l,u,m.add (k.mul (l.sub u))⟩
  · exact ⟨u,l,m.add (k.mul (u.sub l))⟩

theorem lift (a : RailData s R) (d : Side) (v : PointData s p) :
    VectorData s (fun x => Front.lift d (R x) (p x)) := by
  have y := a.idx.add (a.coefficient.mul v.fst)
  have z := a.tilt.mul v.snd
  cases d
  · exact ⟨y.add z,v.fst,v.snd⟩
  · exact ⟨v.fst,y.sub z,v.snd⟩

theorem move (a : RailData s R) (d : Side) (h : Scalar s q) (v : PointData s p) :
    VectorData s (fun x => Front.move d (R x) (q x) (p x)) :=
  (a.axis d).motion (a.hinge d) h (a.lift d v)

theorem finish (a : RailData s R) (d : Side) (v : PointData s p) :
    VectorData s (fun x => Front.move d (R x) (Front.flat d (R x)) (p x)) :=
  a.move d (a.flat d) v

#print axioms move
#print axioms finish
end FreeNet.Distributed.Twelve.ShellScale.Code.RailData
