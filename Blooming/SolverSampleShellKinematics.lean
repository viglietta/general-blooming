import SolverBookAperture
import SolverSampleShellFrame
import SectionTurn

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Basis
open SaddleKin (V dot sub add sm transform coords)
open SaddleKin.Frame
open SaddleMount.DividerPose (Pivot)
open Real

theorem double_cross (d w : V) :
    SaddleKin.cross d (SaddleKin.cross d w) =
    sub (sm (dot d w) d) (sm (SaddleKin.sq d) w) := by
  ext <;> simp only [SaddleKin.cross,SaddleKin.sq,sub,sm,dot] <;> ring

theorem transform_dot (d w v : V) (s t : ℝ) (q : SaddleKin.sq d = 1)
    (e : dot v d = 0) :
    dot v (transform d s t w) = (1-t)*dot v w + s*dot v (SaddleKin.cross d w) := by
  have a (x y : V) : dot v (add x y) = dot v x + dot v y := by
    simp only [add,dot]
    ring
  have b (x y : V) : dot v (sub x y) = dot v x - dot v y := by
    simp only [sub,dot]
    ring
  rw [transform,a,a,scalar,scalar,double_cross,b,scalar,scalar,q,e]
  ring

variable (F : SaddleKin.Frame) (θ : ℝ)

def rotate : Pivot := ⟨F.z,F.origin,sin θ,cos θ⟩

theorem radial (p : V) :
    F.basis (coords ((rotate F θ).move p)) =
      turn 0 0 θ (F.basis (coords p)) := by
  have x (w : V) : dot F.x (SaddleKin.cross F.z w) = -dot F.y w := by
    rw [SaddleKin.Frame.x,vector_triple,F.orth,F.sz]
    ring
  have y (w : V) : dot F.y (SaddleKin.cross F.z w) = dot F.x w := by
    simp only [SaddleKin.Frame.x,SaddleKin.cross,dot]
    ring
  have z (w : V) (s t : ℝ) : dot F.z (transform F.z s t w) = dot F.z w := by
    simp only [dot,transform,add,sm,SaddleKin.cross]
    ring
  have u (w : V) : sub (add F.origin w) F.origin = w := by
    ext <;> simp [add,sub]
  change F.localize ((rotate F θ).move p) = turn 0 0 θ (F.localize p)
  simp only [localize,turn,rotate,Pivot.move,u,transform_dot _ _ _ _ _ F.sz F.xz,
    transform_dot _ _ _ _ _ F.sz F.orth,x,y,z,Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem section_plane (p : Point) :
    let x := F.basis p
    let y := F.basis (coords ((rotate F θ).move (SaddleKin.point p)))
    (y.1,y.2.1) = inLeaf θ x.1 (-x.2.1) := by
  simp only [radial,turn,inLeaf,show coords (SaddleKin.point p) = p from rfl]
  exact Prod.ext (by ring) (by ring)

#print axioms radial
#print axioms section_plane
end Basis
end TriangleTree.Book.Jacket
