import SolverShellShiftPose

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
set_option maxHeartbeats 300000
variable {Ω : Type} {s : Ω → Word} {r : Ω → ℝ} {J : Ω → Type}

structure StripData (s : Ω → Word) {r : Ω → ℝ} {J : Ω → Type}
    (D : ∀ x, Strip (r x) (J x)) (j : ∀ x, J x) : Prop where
  rail : RailData s (r:=r) (fun x => (D x).toRail)
  site : Scalar s (fun x => (D x).site (j x))
  lo : Scalar s (fun x => ((D x).band (j x)).lo)
  hi : Scalar s (fun x => ((D x).band (j x)).hi)
  shift : Scalar s (fun x => (D x).shift (j x))

namespace StripData
variable {D : ∀ x, Strip (r x) (J x)} {j : ∀ x, J x} {w : Ω → ℝ}

theorem joint (a : RailData s (r:=r) (fun x => (D x).toRail)) (t : Scalar s w) :
    PointData s (fun x => (D x).joint (w x)) := by
  have u := ((((Scalar.one s).div (a.radius.pow 40)).neg).mul a.center).add t
  have b := a.offset.add (a.slope.mul u)
  have c := (a.sign.mul (a.radius.pow 10)).mul (b.sub u)
  exact ⟨u,((Scalar.one s).div (a.radius.pow 3)).add c⟩

theorem dot (a : StripData s D j) (t : Scalar s w) :
    PointData s (fun x => (D x).dot (j x) (w x)) := by
  have r20 := a.rail.radius.pow 20
  have m := ((Scalar.numeral s 2).mul r20).mul a.site
  have y := r20.mul ((a.site.pow 2).sub (a.rail.idx.pow 2))
  have c := (y.sub (m.mul a.site)).add a.shift
  exact ⟨t,a.rail.sign.mul ((m.mul t).add c)⟩

theorem left (a : StripData s D j) :
    PointData s (fun x => (D x).dot (j x) ((D x).l (j x))) :=
  a.dot (a.site.add ((a.rail.radius.pow 24).mul
    (a.lo.sub ((Scalar.one s).div (Scalar.numeral s 32)))))

theorem right (a : StripData s D j) :
    PointData s (fun x => (D x).dot (j x) ((D x).b (j x))) :=
  a.dot (a.site.add ((a.rail.radius.pow 24).mul
    (a.hi.add ((Scalar.one s).div (Scalar.numeral s 32)))))

theorem first (a : StripData s D j) :
    PointData s (fun x => (D x).one (j x)) :=
  a.dot ((a.site.add ((a.rail.radius.pow 24).mul a.lo)).sub (a.rail.radius.pow 26))

theorem last (a : StripData s D j) :
    PointData s (fun x => (D x).two (j x)) :=
  a.dot ((a.site.add ((a.rail.radius.pow 24).mul a.lo)).add (a.rail.radius.pow 26))

#print axioms left
#print axioms first
end StripData
end FreeNet.Distributed.Twelve.ShellScale.Code
