import SolverFanWriteMounted
import SolverFanWriteOffsets
import SolverFanWriteOrientation
import SolverSampleShellOptics

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open SaddleKin (Frame)
open SaddlePolygon.Ortho (Slice)
open Paired (Spatial)
open Real
variable {r δ t : X → ℝ} {I : ∀ x, SingleCut.Instance (n x)}

namespace FrameData

theorem identity (s : X → Word) : FrameData s (fun _ => Clear.unaltered) := by
  constructor
  intro Y v k _ p u
  exact u

theorem compose {E F : X → Placement} (a : FrameData s E) (b : FrameData s F) :
    FrameData s (fun x => Attach.compose (E x) (F x)) := by
  constructor
  intro Y v k h p u
  exact a.read k h (p:=fun y => (F (k y)).f (p y)) (b.read k h (p:=p) u)

theorem inserted {E : X → Placement} (a : FrameData s E) (b : Bool) :
    FrameData s (fun x => Grid.insert (E x) b) := by
  constructor
  intro Y v k h p u
  exact a.read k h (p:=fun y => Grid.orient b (p y))
    ⟨u.fst,u.snd,(read_sign v b).mul u.thd⟩

theorem reindex {F : X → Frame} (a : Paired.FrameData s F)
    (k : Y → X) (d : Computes v (fun y => s (k y))) :
    Paired.FrameData v (fun y => F (k y)) :=
  ⟨vector_lift a.origin k d,vector_lift a.y k d,vector_lift a.z k d⟩

theorem flat {G : X → Slice} (a : Paired.FrameData s (fun x => (G x).frame)) :
    FrameData s (fun x => (G x).place) := by
  constructor
  intro Y v k h p u
  exact (reindex a k h).globalize (P:=fun y => ((p y).1,(p y).2.2,(p y).2.1))
    ⟨u.fst,u.thd,u.snd⟩

theorem turned {p : X → Point} (h : PhaseData s φ) (u : Spatial s p) :
    Spatial s (fun x => SaddleShell.turn 0 0 (φ x-π) (p x)) := by
  have c : Scalar s (fun x => cos (φ x-π)) :=
    h.cos.neg.change fun _ => by rw [cos_sub,cos_pi,sin_pi]; ring
  have a : Scalar s (fun x => sin (φ x-π)) :=
    h.sin.neg.change fun _ => by rw [sin_sub,cos_pi,sin_pi]; ring
  have z := Scalar.zero s
  exact ⟨(z.add ((u.fst.sub z).mul c)).sub ((u.snd.sub z).mul a),
    (z.add ((u.fst.sub z).mul a)).add ((u.snd.sub z).mul c),u.thd⟩

theorem leaf (d : SaddleKin.Side) {R : ∀ x, Rail (r x)}
    (H : ∀ x, Front.Sound d (R x)) (a : ShellScale.Code.RailData s R)
    (q : Scalar s t) : FrameData s (fun x => (H x).place (t x)) := by
  have l := Paired.Angle.blade d a q
  have e : PhaseData s (fun x => Front.inclination d (R x) (t x)) := ⟨l.u,l.c⟩
  have g := Paired.blade_frame d H a
  constructor
  intro Y v k h p u
  have w := turned (p:=fun y => ((p y).1,(p y).2.2,(p y).2.1))
    (e.lift k h) ⟨u.fst,u.thd,u.snd⟩
  exact (reindex g k h).globalize w

#print axioms flat
#print axioms leaf
end FrameData
end TriangleTree.Book.Jacket
