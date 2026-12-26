import GridIndexedCalculate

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
set_option maxHeartbeats 165000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Source
variable (v : Source)
def six (D : Stamp v.I) (t : Piece v.I) :=
  (sites v.I t).map fun i => (v.r i,D.P i)

def ask (t : Piece v.I) := pairWords (v.header t) (v.record 17 t)

def replies (t : Piece v.I) := v.six (result v.I v.grid v.bits v.west v.east t) t

def taskList (ts : List (Piece v.I)) := FiniteDrawing.Binary.pack v.ask ts

def values (ts : List (Piece v.I)) := v.solution ts ∘ v.r.symm

theorem assemble (ts : List (Piece v.I)) :
    assign v.data (ts.flatMap v.replies) = v.values ts := by
  have eq : ts.flatMap v.replies =
      (ts.flatMap (writes v.I v.grid v.bits v.west v.east)).map (Prod.map v.r id) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons,ih,List.flatMap_cons,List.map_append,replies,six,writes,List.map_map]
      rfl
  rw [eq,data,Wing.Zig.rename_assign]
  rfl
end Source

variable {X : Type} {s : X → Word} {v : X → Source}
variable {t : ∀ x, Piece (v x).I} {i j : ∀ x, Identifier (v x).I} {D : ∀ x, Stamp (v x).I}

theorem StampQ.six (a : StampQ s v D) (h : HeaderQ s v t) :
    Computes s (fun x => FiniteDrawing.Binary.pack vertexCode ((v x).six (D x) (t x))) := by
  have entry {i : ∀ x, Identifier (v x).I} (u : IDQ s v i) (b : Bool) :=
    (u.address b).pair (a.point u b)
  exact (entry h.fst false).pair ((entry h.fst true).pair
    ((entry h.snd false).pair ((entry h.snd true).pair
      ((entry h.tip false).pair ((entry h.tip true).pair (Computes.const s []))))))

theorem FrameQ.reply (f : FrameQ s v)
    (u : Computes s (fun x => (v x).ask (t x))) :
    Computes s (fun x => FiniteDrawing.Binary.pack vertexCode ((v x).replies (t x))) :=
  (f.result (t:=t) u.snd).six (header_time (t:=t) u.fst)

variable {ts : ∀ x, List (Piece (v x).I)}

theorem entries_writer (u : Computes s (fun x => (v x).code))
    (a : Computes s (fun x => FiniteDrawing.Binary.pack (v x).ask (ts x))) :
    Computes s (fun x => FiniteDrawing.Binary.pack vertexCode ((ts x).flatMap (v x).replies)) := by
  apply flatten (f:=fun x => (v x).ask) (l:=ts) (j:=fun x => vertexCode (m:=Fintype.card (Site (v x).I)))
    (fun x => (v x).replies) a
  refine FrameQ.reply (s:=Computes.extend s (fun x => (v x).ask)) (v:=fun y => v y.1) (t:=fun y => y.2) ?_ ?_
  · refine frame_time (s:=Computes.extend s (fun x => (v x).ask)) (v:=fun y => v y.1) ?_
    exact u.weaken (fun x => (v x).ask)
  exact Computes.inner s (fun x => (v x).ask)

theorem table_writer (u : Computes s (fun x => (v x).code))
    (a : Computes s (fun x => FiniteDrawing.Binary.pack (v x).ask (ts x))) :
    Table s (n:=fun x => Fintype.card (Site (v x).I)) (fun x => (v x).values (ts x)) := by
  have l := entries_writer (v:=v) (ts:=ts) u a
  have g := (frame_time (v:=v) u).data
  apply (table_time (ps:=fun x => (ts x).flatMap (v x).replies) g l).change
  intro x
  exact congrArg (fun m => FiniteDrawing.Binary.pack vcode (List.ofFn m)) ((v x).assemble (ts x))

theorem point_writer (u : Computes s (fun x => (v x).code))
    (a : Computes s (fun x => FiniteDrawing.Binary.pack (v x).ask (ts x)))
    {i : ∀ x, Site (v x).I} (j : Tally s (fun x => ((v x).r (i x)).val)) :
    VecQ s (fun x => (v x).solution (ts x) (i x)) := by
  have h := table_writer (v:=v) (ts:=ts) u a
  apply (h.point (a:=fun x => (v x).r (i x)) j).change
  intro x
  exact congrArg (fun r => vcode ((v x).solution (ts x) r)) ((v x).r.symm_apply_apply (i x))

#print axioms point_writer
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
