import SolverSampleShellKinematics
import PolygonOrthoBasis

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddleKin (V dot sm sub qDir upN normalized coords frame_height Frame)
open SaddlePolygon.Ortho (Slice basis_mix mix)
open FreeNet.Distributed.Twelve.Front (depth)
open Attach Attach.Backbone
variable {r : ℝ} {a c p : V}

structure Base (r : ℝ) (a c : V) : Prop where
  back : Backbone r a c
  lo : depth r a = 0
  hi : depth r c = 0

namespace Base
variable (G : Base r a c)

def frame : SaddleKin.Frame where
  origin := a
  y := upN (r^10)
  z := direction a c
  sy := SaddleKin.norm_unit (SaddleKin.q_pos _)
  sz := G.back.unit
  orth := by
    have w := Clear.tangent_axis G.lo G.hi
    unfold Clear.tangentAt at w
    rw [upN,normalized,Frame.flip,Frame.scalar,Frame.flip]
    simp only [dot,qDir,w]
    ring

theorem height (P : Point) :
    (G.frame.basis P).2.1 = depth r (Frame.xyz P) / Real.sqrt (SaddleKin.sq (qDir (r^10))) :=
  frame_height G.frame (K:=r^10) (M:=1/r^3) rfl G.lo P

def terrain (r : ℝ) (x : XY) : V := ⟨x.1,x.2,1/r^3+r^10*(x.1-x.2)⟩

def slice : Slice where
  frame := G.frame
  space x := coords (terrain r x)
  embedded := fun _ _ e => Prod.ext (congrArg (fun Q : Point => Q.1) e) (congrArg (fun Q : Point => Q.2.1) e)
  planar x := by
    rw [G.height]
    change SaddleKin.Q _ _ (terrain r x) / _ = _
    simp [terrain,SaddleKin.Q]
  affine x y u := by
    rw [← basis_mix]
    apply congrArg G.frame.basis
    simp only [mix,mix3,terrain,coords,Prod.mk.injEq]
    exact ⟨trivial,trivial,by ring⟩

theorem space (w : depth r p = 0) : G.slice.space (p.x,p.y) = coords p := by
  have e : 1/r^3+r^10*(p.x-p.y) = p.z := sub_eq_zero.mp w
  exact Prod.ext rfl (Prod.ext rfl e)

theorem axis (w : depth r p = 0) :
    (G.frame.basis (coords p)).1 =
      (1/Real.sqrt (SaddleKin.sq (qDir (r^10)))) * (1/span a c) *
      (1+2*(r^10)^2)*(-projected a c p) := by
  have h := Clear.tangent_diff G.lo w
  have k := Clear.tangent_diff G.lo G.hi
  simp only [Clear.tangentAt,sub] at h k
  change dot (SaddleKin.cross (upN (r^10)) (direction a c)) (sub p a) = _
  simp only [upN,normalized,direction,dot,SaddleKin.cross,sm,qDir,sub,projected,h,k]
  ring

#print axioms frame
#print axioms slice
#print axioms axis
end Base
end Grid
end TriangleTree.Book.Jacket
