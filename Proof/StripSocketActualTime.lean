import StripSocketArmTime

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane meet rear)
open SaddleMount.Strip.Source
open SaddleMount.Strip (parameter)
open Socket Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {X : Type} {s : X → Word} {n k i j : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {t : ∀ x, DividerTree.Support (groups (I x))} {b : ∀ x, Blade (I x)}
  {m : X → ℕ} {c : ∀ x, DividerTree.Support (m x)}

theorem phase_info (w : Tally s (fun x => DividerTree.phase (c x))) :
    Tally s (fun x => Socket.depth (c x)) ∧ Computes s (fun x => [Socket.turn (c x)]) := by
  constructor
  · apply (Count.half (w.add (Tally.const s 1))).change
    intro x
    dsimp only
    congr 1
    rcases c x with _ | ⟨(_|_),i⟩ <;> simp [DividerTree.phase,Socket.depth] <;> omega
  · apply (Count.eq (Count.parity (Count.sub w (Tally.const s 1))) (Tally.const s 1)).change
    intro x
    rcases c x with _ | ⟨(_|_),i⟩ <;> simp [DividerTree.phase,Socket.turn]

def march {m : ℕ} (J : SingleCut.Instance m) (j : ℕ) (t : DividerTree.Support (groups J)) :=
  route (rootPlane (datum J) (accuracy J j)) (series J j (Socket.turn t)) (accuracy J j)
    (Socket.depth t) (depth_bound t)

def pFile {m : ℕ} (J : SingleCut.Instance m) (j : ℕ) (d : Bool) :=
  pinTable (series J j d) (fun _ => crease (accuracy J j))

namespace Start
variable (a : Start s I)
include a

theorem sourcePins (h : Tally s j) (d : Bool) :
    Computes s (fun x => pFile (I x) (j x) d) := by
  have w := (a.map FreeNet.Source.Wire.writer_poly).change
    (g:=fun x => FreeNet.Source.Wire.wiring (I x)) (fun x => FreeNet.Source.Wire.writer_spec (I x))
  exact a.width.sourceRadius.orderPins d (a.accuracy_time h) (SourceCount.size_time w)

theorem pins (h : Tally s j) (f : Tally s (fun x => DividerTree.phase (t x))) :
    Computes s (fun x => pFile (I x) (j x) (Socket.turn (t x))) := by
  have z := (phase_info (c:=t) f).2
  apply (z.choose (a.sourcePins h true) (a.sourcePins h false)).change
  intro x
  cases Socket.turn (t x) <;> rfl

theorem walk (h : Tally s j) (f : Tally s (fun x => DividerTree.phase (t x))) :
    Computes s (fun x => traceCode (march (I x) (j x) (t x))) := by
  have r := a.width.sourceRadius.supportRaw.rootPlane (a.accuracy_time h)
  exact hinges_time (p:=fun x => series (I x) (j x) (Socket.turn (t x)))
    (u:=fun x _ => crease (accuracy (I x) (j x))) r (a.pins (t:=t) h f)
    (phase_info (c:=t) f).1 (fun x => depth_bound (t x))

theorem localSide {g : X → Plane} (h : Tally s j)
    (f : Tally s (fun x => DividerTree.phase (t x))) (z : PlaneQ s g) :
    PlaneQ s (fun x => sideAt (rootPlane (datum (I x)) (accuracy (I x) (j x)))
      (series (I x) (j x) (Socket.turn (t x))) (accuracy (I x) (j x)) (Socket.depth (t x)) (g x)) :=
  side_cost (p:=fun x => series (I x) (j x) (Socket.turn (t x)))
    (a.width.sourceRadius.supportRaw.rootPlane (a.accuracy_time h)) z
    (a.pins (t:=t) h f) (a.accuracy_time h) (phase_info (c:=t) f).1 (fun x => depth_bound (t x))

end Start

#print axioms Start.localSide
end PairedInteger.Strip
end
