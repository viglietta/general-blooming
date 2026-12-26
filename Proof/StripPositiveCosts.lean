import StripPositiveRead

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
variable (a : Start s I)
include a

theorem blade_cost (u : Tally s j) (h : Computes s (fun x => Serial.code (b x))) (w : Tally s k) :
    PlaneQ s (fun x => freeWall (I x) (j x) (.inr (b x)) (k x)) := by
  let q : ∀ x, Tile (I x) := fun x => .inr (b x)
  have e : Computes s (fun x => Serial.code (q x)) := (Computes.const s [true]).cat h
  have l := a.size (t:=q) e
  have g := a.socket_time (b:=b) e
  have r := Serial.mountCost a (fun x => Serial.ordered (I x)) (j:=b) h
  have y := side_cost (i:=q) a e w g.blade
  have z := a.accuracy_time u
  have f := g.blade.rootPlane z
  have tip (a₁ : ℕ) : PlaneQ s (fun x => tipWall (I x) (j x) (b x) (label (I x) (q x) a₁)) :=
    plane_if (eq_time g.p (a.coords (t:=q) e (Tally.const s a₁)).1)
      (a.wall_time (b:=b) u g r g.before (g.x.sub g.p))
      (a.wall_time (b:=b) u g r g.after (g.y.sub g.q))
  have inner : PlaneQ s (fun x => innerWall (I x) (j x) (b x) (k x)) :=
    (f.stripFresh (f.tangentPlane y z) z.stripParameter).carry
      (a.walk (t:=fun x => owner (I x) (b x)) u r)
  exact plane_if (Count.eq w (Tally.const s 1)) (tip 1)
    (plane_if (Count.eq (w.add (Tally.const s 1)) l) (tip 0) inner)

theorem wall_cost (u : Tally s j) (h : Computes s (fun x => Serial.code (i x))) (w : Tally s k) :
    PlaneQ s (fun x => freeWall (I x) (j x) (i x) (k x)) := by
  let L := Serial.labels (fun x => DividerTree.Support (groups (I x)))
  let B := Serial.labels (fun x => Blade (I x))
  refine tile_branch (i:=i) h (fun x v => freeWall (I x) (j x) v (k x)) ?_ ?_
  · exact band_cost (s:=Computes.extend s L) (I:=fun y => I y.1) (t:=fun y => y.2)
      (a.weaken L) (u.weaken L) (Computes.inner s L) (w.weaken L)
  exact blade_cost (s:=Computes.extend s B) (I:=fun y => I y.1) (b:=fun y => y.2)
    (a.weaken B) (u.weaken B) (Computes.inner s B) (w.weaken B)

#print axioms wall_cost
end Read
end PairedInteger.Strip.Topology
