import GridIndexedTransport
import GridIndexedPanelTime
import QuantFaceTime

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
set_option maxHeartbeats 570000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

structure Source where
  k : ℕ
  I : SingleCut.Instance k
  r : Site I ≃ Fin (Fintype.card (Site I))
  input : Points I
  e : ℕ
  west : V
  east : V

namespace Source
variable (v : Source)
def size := Fintype.card (Site v.I)
def labels := (hub v.I).rename v.r
def raw := v.input ∘ v.r.symm
def B := measure v.labels v.raw (v.e+1)
def p := PairedInteger.Anchored.precision v.size (v.e+1) 0 v.B
def grid := (hub v.I).grid v.input (fun i => (v.r i).val) (v.e+1) v.B v.size
def bits := allowance v.I v.B v.p (accuracy v.e v.B v.p)
def data := v.grid ∘ v.r.symm
def point := skeleton v.I v.grid v.bits v.west v.east
def base := v.point ∘ v.r.symm
def pin := (hub v.I).port v.grid v.bits v.west v.east
def side := panels v.I v.grid v.bits v.west v.east
def mapped (b : Bool) := (v.side b).map (Panel.rename v.r)
def reps (b c : Bool) := v.r ∘ rail v.I b c
def entries := (initialEntries v.I v.grid v.bits v.west v.east).map (Prod.map v.r id)
def codeRail (b : Bool) := pairWords (ones (count v.I b))
  (pairWords (railCode (count v.I b) (v.reps b) false) (railCode (count v.I b) (v.reps b) true))
def code := pairWords (FiniteDrawing.Binary.pack vcode (List.ofFn v.raw))
  (pairWords (hubCode v.labels) (pairWords (ones v.e)
  (pairWords (ecode (v.west,v.east)) (pairWords (v.codeRail false) (v.codeRail true)))))
def solution := output v.I v.grid v.bits v.west v.east
def direction := normal v.I v.grid v.bits v.west v.east

theorem extent (i : Site v.I) : ‖(hub v.I).boost v.input i‖ ≤ 2^v.B := by
  have z := measure_ok v.labels v.raw (v.e+1) (v.r i)
  unfold B
  simpa only [labels,raw,Wing.Hub.rename,Wing.Hub.boost,Wing.Hub.scale,
    Function.comp_apply,Equiv.symm_apply_apply] using z

theorem pin_eq (a b : Bool) : v.labels.port v.data v.bits v.west v.east a b = v.pin a b := by
  rw [labels,Wing.Hub.rename_port]
  have eq : v.data ∘ v.r = v.grid := by funext i; simp [data]
  rw [eq]; rfl

theorem side_eq (b : Bool) :
    Wing.Zig.batch v.data v.bits (v.pin b b) (Wing.Zig.line (v.reps b) (count v.I b)) = v.mapped b := by
  rw [show v.reps b = (fun c => v.r ∘ rail v.I b c) by rfl,Wing.Zig.rename_line,Wing.Zig.rename_batch]
  have eq : v.data ∘ v.r = v.grid := by funext i; simp [data]
  rw [eq]; rfl

theorem base_eq :
    assign (assign v.data v.entries)
      ((v.mapped false).flatMap Panel.points ++ (v.mapped true).flatMap Panel.points) = v.base := by
  rw [data,entries,Wing.Zig.rename_assign,initial_ok,mapped,mapped,
    Wing.Zig.rename_points,Wing.Zig.rename_points,←List.map_append,Wing.Zig.rename_assign]
  rfl
end Source

variable {X : Type} {s : X → Word} {v : X → Source}

structure FrameQ (s : X → Word) (v : X → Source) : Prop where
  data : Table s (n:=fun x => (v x).size) (fun x => (v x).data)
  bits : Tally s (fun x => (v x).bits)
  labels : Computes s (fun x => hubCode (v x).labels)
  pin : ∀ a b, BoundaryQ s (fun x => (v x).pin a b)
  panels : ∀ b, Computes s (fun x => FiniteDrawing.Binary.pack PathList.panelCode ((v x).mapped b))
  base : Table s (n:=fun x => (v x).size) (fun x => (v x).base)

theorem frame_time (u : Computes s (fun x => (v x).code)) : FrameQ s v := by
  have t : Table s (n:=fun x => (v x).size) (fun x => (v x).raw) := u.fst
  have q := u.snd.fst
  have e : Tally s (fun x => (v x).e+1) := Tally.add u.snd.snd.fst (Tally.const s 1)
  obtain ⟨_,b,d⟩ := anchor_time (h:=fun x => (v x).labels) t q e
  have data : Table s (n:=fun x => (v x).size) (fun x => (v x).data) :=
    d.change fun x => congrArg (fun f => FiniteDrawing.Binary.pack vcode (List.ofFn f))
      (grid_transport (v x).I (v x).r (v x).input ((v x).e+1) (v x).B)
  have p := precision_time t.size e b
  have a (j : Bool) : Computes s (fun x => (v x).codeRail j) := by
    cases j
    · exact u.snd.snd.snd.snd.fst
    exact u.snd.snd.snd.snd.snd
  have c (j : Bool) : Tally s (fun x => count (v x).I j) := (a j).fst
  have m := (c false).add (c true)
  let C := Tally.const s
  have l := (((C 3).mul p).add ((C 2).mul (b.add (C 2)))).add (C 9)
  have toll := (((C 4).mul (b.marginBits p)).add ((C 2).mul (b.add (C 3)))).add (C 20)
  have K : Tally s (fun x => (v x).bits) :=
    bits_time b p (budget_time b p m ((e.add l).add ((C 17).mul toll)))
  have r : VecQ s (fun x => (v x).west) := u.snd.snd.snd.fst.fst
  have w : VecQ s (fun x => (v x).east) := u.snd.snd.snd.fst.snd
  have P (i j : Bool) : BoundaryQ s (fun x => (v x).pin i j) :=
    (port_time (h:=fun x => (v x).labels) data K r w q i j).change
      fun x => congrArg boundaryCode ((v x).pin_eq i j)
  have F (j : Bool) : Computes s (fun x => FiniteDrawing.Binary.pack PathList.panelCode ((v x).mapped j)) := by
    have R : Rails s (fun x => count (v x).I j) (m:=fun x => (v x).size) (fun x => (v x).reps j) := by
      intro i
      cases i
      · exact (a j).snd.fst
      exact (a j).snd.snd
    exact (batch_time (ws:=fun x => Wing.Zig.line ((v x).reps j) (count (v x).I j))
      data K (P j j) (line_time R (c j))).change
      fun x => congrArg (FiniteDrawing.Binary.pack PathList.panelCode) ((v x).side_eq j)
  refine ⟨data,K,q,P,F,?_⟩
  have L : Computes s (fun x => FiniteDrawing.Binary.pack vertexCode (v x).entries) :=
    (q.snd.fst.fst.pair (P false false).c).pair ((q.snd.fst.snd.pair (P true true).c).pair
      ((q.snd.snd.fst.pair (P false false).d).pair ((q.snd.snd.snd.pair (P true true).d).pair
        (Computes.const s []))))
  have J (i : Bool) := (panel_tables (zs:=fun x => (v x).mapped i) (F i)).1
  have M := PathList.append (f:=fun x => vertexCode (m:=(v x).size)) (J false) (J true)
  apply (table_time (ps:=fun x => ((v x).mapped false).flatMap Panel.points ++
    ((v x).mapped true).flatMap Panel.points) (table_time (ps:=fun x => (v x).entries) data L) M).change
  intro x
  exact congrArg (fun f => FiniteDrawing.Binary.pack vcode (List.ofFn f)) ((v x).base_eq)

#print axioms frame_time
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
