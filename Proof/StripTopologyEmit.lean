import StripTopologyRoute
import StripTopologySwingTime
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleMount.EffectivePlane (Plane)
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {i j : ∀ x, Tile (I x)} {v : ∀ x, Fin (sideCount (I x) (i x))}
    {k : X → ℕ} {P : ∀ x, Pattern (I x)} {H : ∀ x, (P x).Coating (k x)}

namespace Read
variable {d b : X → Bool}

theorem toggle (a : Computes s (fun x => [d x])) (h : Computes s (fun x => [b x])) :
    Computes s (fun x => [!d x && b x]) := by
  apply (a.choose (Computes.const _ [false]) h).change
  intro x
  cases d x <;> simp [List.headD]

theorem cond {x y : X → Vec} (a : Computes s (fun x => [d x]))
    (f : VecQ s x) (g : VecQ s y) :
    VecQ s (fun i => if d i then x i else y i) := by
  apply (a.choose f g).change
  intro i
  dsimp only
  cases d i <;> rfl

theorem swings (a : Start s I) (t : Computes s (fun x => Serial.code (i x)))
    (u : Tally s (fun x => (v x).val)) : Computes s (fun x => [dangling (i x) (v x)]) :=
  ((root (i:=i) a t).both (Flag.eq u (Tally.const s 0))).neg.run

end Read

namespace Reader
open Pattern.Coating (zeroSlot)
variable (w : Reader s H) {e : ∀ x, Fin (sideCount (I x) (i x))} {b d : X → Bool}
include w

theorem root : PlaneQ s (fun x => (H x).rootPlane) :=
  w.base (i:=fun x => Scheme.root (I x)) (Computes.const s [false,true])

theorem bridgePlane : PlaneQ s (fun x => (H x).bridgePlane) :=
  w.cut (i:=fun x => Scheme.root (I x)) (v:=fun x => zeroSlot (Scheme.root (I x)))
    (Computes.const s [false,true]) (Tally.const s 0) (fun x => bridge (I x))

theorem finish {p : X → Vec} (r : Computes s (fun x => [b x])) (f : VecQ s p) :
    VecQ s (fun x => (H x).finish (b x) (p x)) := by
  have u := Read.inward w.root f
  exact Read.cond r (Read.turn w.root w.bridgePlane u w.depth) u

theorem emit (t : Computes s (fun x => Serial.code (i x)))
    (q : Tally s (fun x => (v x).val)) (a : Computes s (fun x => [d x]))
    (h : Computes s (fun x => [b x])) (f : VecQ s (fun x => (H x).initialAt (i x) (e x) (v x) (d x) (b x))) :
    EntryQ s (fun x => (H x).emit (i x) (e x) (v x) (d x) (b x)) := by
  have r := Read.toggle a h
  exact EntryQ.mk (Read.inward w.root (w.vertex (i:=i) (v:=v) t q h))
    (w.finish r (w.follow (i:=i) t r f))

theorem cap (t : Computes s (fun x => Serial.code (i x)))
    (q : Tally s (fun x => (v x).val)) (h : Computes s (fun x => [b x])) :
    EntryQ s (fun x => (H x).emit (i x) (zeroSlot _) (v x) false (b x)) :=
  w.emit (i:=i) (e:=fun x => zeroSlot (i x)) (v:=v) (d:=fun _ => false)
    t q (Computes.const s [false]) h (w.vertex (i:=i) (v:=v) t q h)

theorem wall (t : Computes s (fun x => Serial.code (i x)))
    (p : Tally s (fun x => (e x).val)) (u : ∀ x, Free (I x) (i x) (e x).val)
    (q : Tally s (fun x => (v x).val)) (b : Bool) :
    EntryQ s (fun x => (H x).emit (i x) (e x) (v x) (dangling (i x) (e x)) b) := by
  have a := Read.swings (i:=i) (v:=e) w.source t p
  have y := w.vertex (i:=i) (v:=v) (r:=fun _ => b) t q (Computes.const s [b])
  have r := Read.slide (w.base (i:=i) t) (w.cut (i:=i) (v:=e) t p u) y w.depth
    (Q.const s (layer b))
  exact w.emit (i:=i) (e:=e) (v:=v) (b:=fun _ => b) t q a (Computes.const s [b])
    (Read.cond a r y)

#print axioms cap
#print axioms wall
end Reader
end PairedInteger.Strip.Topology
end
