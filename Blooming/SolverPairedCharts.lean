import SolverPairedFrames
import SolverShellShiftFacets
import SolverShellShiftPose
import DividerSpineFaces

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleKin
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Twelve.Scale I r D)

def sheetFrame : Tile I → Frame
  | .inl _ => S.dock
  | .inr (.inl l) => (Front.soundL Z S l).sectionFrame
  | .inr (.inr k) => (Front.soundR Z S k).sectionFrame

theorem sheet_place (i : Tile I) (P : SaddleShell.Point) :
    (Z.planar S i).frame.f P = (sheetFrame Z S i).basis.symm (P.1,P.2.2,P.2.1) := by
  rcases i with p|l|k
  · rfl
  · let u := Front.soundL Z S l
    change (u.place (Front.flat .left ((Z.board S).row l))).f P = _
    rw [Front.Sound.place]
    simp only [u.flat_angle,sub_self,SaddleShell.turn_zero]
    rfl
  · let u := Front.soundR Z S k
    change (u.place (Front.flat .right ((Z.board S).col k))).f P = _
    rw [Front.Sound.place]
    simp only [u.flat_angle,sub_self,SaddleShell.turn_zero]
    rfl

theorem chart_read (i : Tile I) (p : SaddlePolygon.Point) :
    ((Z.sheet S (Front.finish Z S) i).chart.f p) =
      let v := (sheetFrame Z S i).basis (Z.spatial S (Front.finish Z S) i p)
      (v.1,v.2.2) := by
  rcases i with x|l|k <;> rfl

section
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {r D : Ω → ℝ}
  {Z : ∀ x, Scheme (I x)} {S : ∀ x, Twelve.Scale (I x) (r x) (D x)}
  {i : ∀ x, Tile (I x)} {P : Ω → SaddleShell.Point}
  {p : Ω → SaddlePolygon.Point}

theorem nominal_read (h : FrameData s (fun x => sheetFrame (Z x) (S x) (i x)))
    (u : Spatial s P) :
    Spatial s (fun x => ((Z x).planar (S x) (i x)).frame.f (P x)) := by
  simp only [sheet_place]
  exact h.globalize (P:=fun x => ((P x).1,(P x).2.2,(P x).2.1)) ⟨u.fst,u.thd,u.snd⟩

theorem chart_data (h : FrameData s (fun x => sheetFrame (Z x) (S x) (i x)))
    (u : Spatial s (fun x => (Z x).spatial (S x) (Front.finish (Z x) (S x)) (i x) (p x))) :
    PointData s (fun x => ((Z x).sheet (S x) (Front.finish (Z x) (S x)) (i x)).chart.f (p x)) := by
  simp only [chart_read]
  exact ⟨(h.localize u).fst,(h.localize u).thd⟩

theorem blade_frame (d : Side) {R : ∀ x, Rail (r x)}
    (H : ∀ x, Front.Sound d (R x)) (a : RailData s R) :
    FrameData s (fun x => (H x).sectionFrame) :=
  ⟨a.hinge d,normalized_data (qDir_data (a.radius.pow 10)),normalized_data (a.axis d)⟩

theorem line_frame (d : Side) {a t : Ω → ℝ} (hr : Scalar s r)
    (ha : Scalar s a) (ht : Scalar s t) :
    FrameData s (fun x => Scheme.lineFrame d (r x) (a x) (t x)) := by
  have k := hr.pow 10
  have m := (Scalar.one s).div (hr.pow 3)
  have z := Scalar.zero s
  have l := ht.add (ha.mul z)
  have b := k.mul ((Scalar.one s).sub ha)
  have e := normalized_data (qDir_data k)
  cases d
  · exact ⟨⟨l,z,m.add (k.mul (l.sub z))⟩,e,
      normalized_data ⟨ha.neg,(Scalar.one s).neg,b⟩⟩
  · exact ⟨⟨z,l,m.add (k.mul (z.sub l))⟩,e,
      normalized_data ⟨Scalar.one s,ha,b⟩⟩

end
#print axioms chart_data
#print axioms nominal_read
#print axioms blade_frame
#print axioms line_frame
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
