import StripPositiveBuild
import StripTopologyWriter
import StripSocketPhysicalTime

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip.Source (rootPlane tangentPlane carryPlanes)
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word} {n k j l : X → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)}
  {b : ∀ x, Blade (I x)} {i : ∀ x, Tile (I x)}
  {t : ∀ x, DividerTree.Support (groups (I x))}

namespace Read

theorem tile_branch (h : Computes s (fun x => Serial.code (i x))) (f : ∀ x, Tile (I x) → Plane)
    (u : PlaneQ (Computes.extend s (Serial.labels (fun x => DividerTree.Support (groups (I x)))))
      (fun y => f y.1 (.inl y.2)))
    (v : PlaneQ (Computes.extend s (Serial.labels (fun x => Blade (I x))))
      (fun y => f y.1 (.inr y.2))) :
    PlaneQ s (fun x => f x (i x)) :=
  Serial.readSum (A:=fun x => DividerTree.Support (groups (I x))) (B:=fun x => Blade (I x))
    (v:=i) h (fun x a => planeCode (f x a)) u v

theorem plane_if {a b : X → Plane} {P : X → Prop} [DecidablePred P]
    (h : Computes s (fun x => [decide (P x)])) (u : PlaneQ s a) (v : PlaneQ s b) :
    PlaneQ s (fun x => if P x then a x else b x) := by
  apply (h.choose u v).change
  intro x
  by_cases e : P x <;> simp [e,List.headD]

theorem side_cost (x : Start s I) (h : Computes s (fun x => Serial.code (i x))) (w : Tally s k)
    (z : PlaneQ s (fun x => rawFace (I x) (i x))) :
    PlaneQ s (fun x => rimRaw (I x) (i x) (k x)) := by
  have g := x.size (t:=i) h
  have t := next_time g w
  have p := (x.coords (t:=i) h w).1
  have q := (x.coords (t:=i) h t).1
  have r := (x.coords (t:=i) h (next_time g t)).1
  exact plane_time p (q.sub p) z.normal (r.sub p)

variable (a : Start s I)
include a

theorem plate_cost (u : Tally s j) (h : Computes s (fun x => Serial.code (b x))) :
    PlaneQ s (fun x => plate (I x) (j x) (b x)) := by
  have g := a.socket_time (b:=b) ((Computes.const s [true]).cat h)
  have r := Serial.mountCost a (fun x => Serial.ordered (I x)) (j:=b) h
  exact (g.blade.rootPlane (a.accuracy_time u)).carry
    (a.walk (t:=fun x => owner (I x) (b x)) u r)

theorem folded_cost (u : Tally s j) (h : Computes s (fun x => Serial.code (i x))) :
    PlaneQ s (fun x => foldedPlane (I x) (j x) (i x)) := by
  let L := Serial.labels (fun x => DividerTree.Support (groups (I x)))
  let B := Serial.labels (fun x => Blade (I x))
  refine tile_branch (i:=i) h (fun x => foldedPlane (I x) (j x)) ?_ ?_
  · exact Start.stand_time (s:=Computes.extend s L) (I:=fun y => I y.1)
      (t:=fun y : Σ x, DividerTree.Support (groups (I x)) => y.2)
      (a.weaken L) (u.weaken L) (Serial.phaseCost (q:=fun y : Σ x, DividerTree.Support (groups (I x)) => y.2)
        (Computes.inner s L))
  exact plate_cost (s:=Computes.extend s B) (I:=fun y => I y.1) (b:=fun y => y.2)
    (a.weaken B) (u.weaken B) (Computes.inner s B)

theorem band_cost (u : Tally s j) (h : Computes s (fun x => Serial.code (t x))) (w : Tally s k) :
    PlaneQ s (fun x => freeWall (I x) (j x) (.inl (t x)) (k x)) := by
  have r := side_cost (i:=fun x => .inl (t x)) a ((Computes.const s [false]).cat h) w
    a.width.sourceRadius.supportRaw
  exact a.band_time (t:=t) u (Serial.phaseCost (q:=t) h) r

#print axioms folded_cost
#print axioms band_cost
end Read
end PairedInteger.Strip.Topology
