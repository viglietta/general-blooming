import StripTopologySample
import SolverTriangularSerialSteps
import SolverShellShiftBranches
import SolverShellShiftFlags
import SolverTriangularSerialSub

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

abbrev Slot (J : SingleCut.Instance m) := Σ i : Tile J, Fin (sideCount J i)
abbrev RimIndex (J : SingleCut.Instance m) (i : Tile J) :=
  {e : Fin (sideCount J i) // Free J i e.val}
abbrev FreeSlot (J : SingleCut.Instance m) := Σ i : Tile J, RimIndex J i

namespace Read
variable (a : Start s I) (t : Computes s (fun x => Serial.code (i x)))

theorem next {d : X → ℕ} {e : ∀ x, Fin (d x)} (l : Tally s d)
    (q : Tally s (fun x => (e x).val)) : Tally s (fun x => (step (e x)).val) := by
  have m := Tally.add q (Tally.const _ 1)
  exact (Count.branch (Count.lt m l) m (Count.const _ 0)).change
    (fun x => congrArg Bridge.Emit.ones (step_eq _).symm)

theorem previous {d : X → ℕ} {e : ∀ x, Fin (d x)} (l : Tally s d)
    (q : Tally s (fun x => (e x).val)) : Tally s (fun x => (back (e x)).val) := by
  have t := Count.const s 1
  exact (Count.branch (Count.eq q (Count.const s 0)) (Count.sub l t) (Count.sub q t)).change
    (fun x => congrArg Bridge.Emit.ones (back_eq _).symm)

include a t
theorem above : Computes s (fun x => Serial.code (parent (I x) (i x))) :=
  Serial.aboveCode a (fun x => Serial.ordered (I x)) (j:=i) t

theorem first : Tally s (fun x => (sides (I x) (i x)).1) :=
  (a.outlineData (t:=i) t).fst.snd.snd.fst

theorem second : Tally s (fun x => (sides (I x) (i x)).2) :=
  (a.outlineData (t:=i) t).fst.snd.snd.snd

theorem root : Flag s (fun x => i x = Scheme.root (I x)) :=
  (Serial.rootFlag a (j:=i) t)

theorem route : Computes s (fun x => pack Serial.code (Paired.steps (build (I x)) (i x))) :=
  Serial.stepCodes a (fun x => Serial.ordered (I x)) (j:=i) t

theorem reverse : Computes s (fun x => pack Serial.code (Paired.steps (build (I x)) (i x)).reverse) :=
  Serial.reverseCodes a (fun x => Serial.ordered (I x)) (j:=i) t

theorem target (p : Tally s k) (r : Computes s (fun x => Serial.code (j x))) :
    Flag s (fun x => Hinge (I x) (i x) (k x) (j x)) := by
  have m := Serial.tiles a
  have l : Flag s (fun x => parent (I x) (j x) = i x) :=
    (m.same (i:=fun x => parent (I x) (j x)) (j:=i) (above (i:=j) a r) t)
  have h : Flag s (fun x => j x = i x) := (m.same (i:=j) (j:=i) r t)
  exact (root (i:=j) a r).neg.both
    ((l.both (Flag.eq (first (i:=j) a r) p)).either (h.both (Flag.eq (second (i:=j) a r) p)))

theorem free (p : Tally s k) : Flag s (fun x => Free (I x) (i x) (k x)) := by
  let L := Serial.labels (fun x => Tile (I x))
  exact Flag.absent (Serial.tiles a) (F:=fun x j => Hinge (I x) (i x) (k x) j)
    (target (s:=Computes.extend s L) (I:=fun y => I y.1) (i:=fun y => i y.1)
      (k:=fun y => k y.1) (j:=fun y => y.2) (a.weaken L) (t.weaken L) (p.weaken L)
      (Computes.inner s L))

theorem edges : Serial.Listed s (fun x => Fin (sideCount (I x) (i x))) :=
  Serial.Listed.fin (a.size (t:=i) t)

theorem rims : Serial.Listed s (fun x => RimIndex (I x) (i x)) := by
  let l := Serial.labels (fun x => Fin (sideCount (I x) (i x)))
  exact (edges (i:=i) a t).subtype (fun x e => Free (I x) (i x) e.val)
    (free (s:=Computes.extend s l) (I:=fun y => I y.1) (i:=fun y => i y.1)
      (k:=fun y => y.2.val) (a.weaken l) (t.weaken l) (Computes.inner s l)).run

omit t in
theorem slots : Serial.Listed s (fun x => Slot (I x)) := by
  let l := Serial.labels (fun x => Tile (I x))
  exact (Serial.tiles a).sigma (B:=fun x i => Fin (sideCount (I x) i))
    (edges (s:=Computes.extend s l) (I:=fun y => I y.1) (i:=fun y => y.2)
      (a.weaken l) (Computes.inner s l))

omit t in
theorem freeSlots : Serial.Listed s (fun x => FreeSlot (I x)) := by
  let l := Serial.labels (fun x => Tile (I x))
  exact (Serial.tiles a).sigma (B:=fun x i => RimIndex (I x) i)
    (rims (s:=Computes.extend s l) (I:=fun y => I y.1) (i:=fun y => y.2)
      (a.weaken l) (Computes.inner s l))

#print axioms route
#print axioms freeSlots
end Read
end PairedInteger.Strip.Topology
end
