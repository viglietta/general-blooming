import SolverPairedParameters
import SolverPairedAngles
import SolverPairedOrientation

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleKin
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)}
  {r D σ : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {S : ∀ x, Twelve.Scale (I x) (r x) (D x)} {i : ∀ x, Tile (I x)}

structure Disk (s : Ω → Word) (Z : ∀ x, Scheme (I x))
    (S : ∀ x, Twelve.Scale (I x) (r x) (D x)) (σ : Ω → ℝ)
    (i : ∀ x, Tile (I x)) : Prop where
  sheet : FrameData s (fun x => sheetFrame (Z x) (S x) (i x))
  chart : ChartData s (fun x =>
    ((Z x).sheet (S x) (Front.finish (Z x) (S x)) (i x)).chart)
  frame : FrameData s (fun x => (Z x).frame (S x) (i x))
  phase : Angle s (fun x => (Z x).angle (S x) (σ x) (Front.dial (r x) (home (I x))) (i x))

namespace Disk

theorem joint {B : ∀ x, Model (I x)}
    (h : Disk s (fun x => (B x).Z) (fun x => (B x).S) (fun x => (B x).σ) i) :
    JointData s (fun x => (B x).A.get (i x)) :=
  ⟨⟨_,h.frame,fun x => (B x).A.frame _⟩,
    h.phase.change (fun x => ((B x).initial _).symm.trans ((B x).A.get _).zero)⟩

theorem bladeL {l : ∀ x, Row (I x)}
    (u : RailData s (fun x => ((Z x).board (S x)).row (l x)))
    (h : Scalar s (fun x => readL (home (I x)) (l x))) :
    Disk s Z S σ (fun x => .inr (.inl (l x))) := by
  have f := blade_frame .left (fun x => Front.soundL (Z x) (S x) (l x)) u
  refine ⟨f,⟨?_⟩,f,Angle.blade .left u (((u.radius.pow 27).mul h).div (Scalar.numeral s 2))⟩
  intro p hp
  exact chart_data (Z:=Z) (S:=S) (i:=fun x => .inr (.inl (l x))) (p:=p)
    f (u.finish .left hp)

theorem bladeR {k : ∀ x, Col (I x)}
    (u : RailData s (fun x => ((Z x).board (S x)).col (k x)))
    (h : Scalar s (fun x => readR (home (I x)) (k x))) :
    Disk s Z S σ (fun x => .inr (.inr (k x))) := by
  have f := blade_frame .right (fun x => Front.soundR (Z x) (S x) (k x)) u
  refine ⟨f,⟨?_⟩,f,Angle.blade .right u (((u.radius.pow 27).mul h).div (Scalar.numeral s 2))⟩
  intro p hp
  exact chart_data (Z:=Z) (S:=S) (i:=fun x => .inr (.inr (k x))) (p:=p)
    f (u.finish .right hp)

theorem support {p : ∀ x, DividerTree.Support (groups (I x))}
    (u : Scalar s r) (a : Angle s σ)
    (c : ChainData s (fun x => (S x).leftChain))
    (v : FrameData s (fun x => (Z x).frame (S x) (.inl (p x)))) :
    Disk s Z S σ (fun x => .inl (p x)) := by
  have f : FrameData s (fun x => (S x).dock) :=
    dock_data ((Scalar.one s).div (u.pow 40)) ((Scalar.one s).div (u.pow 3)) (u.pow 10)
  refine ⟨f,⟨?_⟩,v,a.before⟩
  intro q hq
  exact chart_data (Z:=Z) (S:=S) (i:=fun x => .inl (p x)) (p:=q) f (c.onto u hq)

#print axioms joint
#print axioms bladeL
#print axioms bladeR
#print axioms support
end Disk
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
