import SolverShellShiftVector
import SectionAxes
import DockFrame

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleKin
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {F : Ω → Frame}
  {p : Ω → V} {a b k : Ω → ℝ}

abbrev Spatial (s : Ω → Word) (P : Ω → SaddleShell.Point) :=
  VectorData s (fun x => point (P x))

structure FrameData (s : Ω → Word) (F : Ω → Frame) : Prop where
  origin : VectorData s (fun x => (F x).origin)
  y : VectorData s (fun x => (F x).y)
  z : VectorData s (fun x => (F x).z)

theorem normalized_data (h : VectorData s p) :
    VectorData s (fun x => normalized (p x)) :=
  h.scale ((Scalar.one s).div h.square.sqrt)

theorem qDir_data (h : Scalar s k) : VectorData s (fun x => qDir (k x)) :=
  ⟨h,h.neg,(Scalar.one s).neg⟩

theorem dock_data (ha : Scalar s a) (hb : Scalar s b) (hk : Scalar s k) :
    FrameData s (fun x => dockFrame (a x) (b x) (k x)) := by
  have u := (((Scalar.numeral s 17).neg).mul ha).div (Scalar.numeral s 20)
  have v := normalized_data (qDir_data hk)
  have w : VectorData s (fun _ => across) :=
    ⟨(Scalar.one s).neg,(Scalar.one s).neg,Scalar.zero s⟩
  exact ⟨⟨u,u,hb⟩,v,(normalized_data w).wedge v⟩

namespace FrameData
variable (h : FrameData s F) {P : Ω → SaddleShell.Point}

theorem x (h : FrameData s F) : VectorData s (fun i => (F i).x) :=
  h.y.wedge h.z

theorem localize (h : FrameData s F) (u : Spatial s P) :
    Spatial s (fun i => (F i).basis (P i)) := by
  have v := u.minus h.origin
  exact ⟨h.x.inner v,h.y.inner v,h.z.inner v⟩

theorem globalize (h : FrameData s F) (u : Spatial s P) :
    Spatial s (fun i => (F i).basis.symm (P i)) :=
  h.origin.plus ((h.x.scale u.fst).plus ((h.y.scale u.snd).plus (h.z.scale u.thd)))

#print axioms localize
#print axioms globalize
end FrameData
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
