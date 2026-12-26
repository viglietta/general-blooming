import GridIndexedRead
import IntegerTriangleFileTable

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 210000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}
variable {v : X → Source}

namespace Source
variable (v : Source)
def dilation := (hub v.I).scale v.input
def vertex := PairedInteger.Anchored.restore v.dilation (v.solution (jobs v.I))

theorem dilated : v.labels.scale v.raw = v.dilation := by
  simp only [labels,raw,dilation,Wing.Hub.rename,Wing.Hub.scale,Function.comp_apply,
    Equiv.symm_apply_apply]

theorem positive : 0 < v.dilation := PairedInteger.Anchored.factor_pos _ _ _ _
end Source

namespace SourceQ
variable (w : SourceQ s v) (u : Computes s (fun x => (v x).code))

include u in
theorem dilation : Q s (fun x => ((v x).dilation : ℚ)) := by
  have t : Table s (n:=fun x => (v x).size) (fun x => (v x).raw) := u.fst
  have q := u.snd.fst
  have e : Tally s (fun x => (v x).e+1) := Tally.add u.snd.snd.fst (Tally.const s 1)
  have d := (anchor_time (h:=fun x => (v x).labels) t q e).1
  exact Q.nat (d.change (fun x => congrArg digits (v x).dilated))

include w u
theorem compute_vertex {i : ∀ x, Site (v x).I}
    (a : Tally s (fun x => ((v x).r (i x)).val)) :
    VecQ s (fun x => (v x).vertex (i x)) :=
  (point_writer (v:=v) (ts:=fun x => jobs (v x).I) u w.tasks (i:=i) a).smul (dilation (v:=v) u).inv

omit w in
theorem compute_direction {i : ∀ x, Skin (v x).I}
    (a : Computes s (fun x => (v x).directionCode (i x))) :
    VecQ s (fun x => (v x).direction (i x)) :=
  normal_writer (v:=v) (w:=i) u a

theorem table :
    Transfer.Table s (Address.names (fun x => (v x).I))
      (fun x => Transfer.material (v x).I (v x).vertex) (fun x => (v x).direction) := by
  let c := Address.names (fun x => (v x).I)
  have g := w.weaken c
  have j : Computes (Computes.extend s c) (fun y => (v y.1).code) := u.weaken c
  constructor
  · intro i
    refine g.compute_vertex j (i:=fun y => sewn (v y.1).I y.2 i) ?_
    exact (w.read i).snd
  refine compute_direction (v:=fun y => v y.1) (s:=Computes.extend s c) j (i:=fun y => y.2) ?_
  exact (w.read .apex).fst

#print axioms table
end SourceQ
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
