import SolverPairedDisk
import SolverPairedEndpoints
import SolverPairedRaw
import SolverShellShiftTileCode
import SolverShellShiftRawHead

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

section
variable {n : ℕ} {I : SingleCut.Instance n} (B : Model I) (i : Tile I)
abbrev page := B.Z.sheet B.S (Front.finish B.Z B.S) i
abbrev head := B.Z.rawHead B.S (Front.finish B.Z B.S) i
end

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
  {i j : ∀ x, Tile (I x)}

abbrev TileCode (s : Ω → Word) (i : ∀ x, Tile (I x)) :=
  Computes s (fun x => Serial.code (i x))

abbrev RawCode (s : Ω → Word) (B : ∀ x, Model (I x)) (i : ∀ x, Tile (I x))
    (k : ∀ x, (page (B x) (i x)).original.Edge) :=
  Read s (fun x => page (B x) (i x)) (fun x => head (B x) (i x)) k

structure Whole (s : Ω → Word) (B : ∀ x, Model (I x)) (i : ∀ x, Tile (I x)) : Prop where
  disk : Disk s (fun x => (B x).Z) (fun x => (B x).S) (fun x => (B x).σ) i
  shape : ShapeData s (fun x => (page (B x) (i x)).outline) (fun x => head (B x) (i x))
  path : Route s (fun x => (B x).Z) (fun x => (B x).A.get) i
  back : Computes s (fun x => encodeList ((steps (B x).Z (i x)).reverse.map Serial.code))

structure Scene (s : Ω → Word) (B : ∀ x, Model (I x)) : Prop where
  params : Parameters s B
  tiles : Serial.Listed s (fun x => Tile (I x))
  whole : ∀ i, TileCode s (I:=I) i → Whole s B i
  root : ∀ i, TileCode s (I:=I) i → Flag s (fun x => i x = Scheme.root (I x))
  link : ∀ i j, TileCode s (I:=I) i → TileCode s (I:=I) j →
    Flag s (fun x => (B x).Z.link (i x) (j x))
  parent : ∀ j, TileCode s (I:=I) j → ∀ e : ∀ x, j x ≠ Scheme.root (I x),
    TileCode s (I:=I) (fun x => ((B x).Z.predecessor (j x) (e x)).choose)
  join : ∀ i j, TileCode s (I:=I) i → TileCode s (I:=I) j →
    ∀ e : ∀ x, (B x).Z.link (i x) (j x),
    RawCode s B i (fun x => Scheme.Joints.parentEdge (B x).Z (B x).S (e x)) ∧
    RawCode s B j (fun x => Scheme.Joints.childEdge (B x).Z (B x).S (e x))

def Platform (s : Ω → Word) (B : ∀ x, Model (I x)) : Prop :=
  ∀ {Y : Type} {v : Y → Word} (f : Y → Ω), Computes v (fun y => s (f y)) →
    Scene v (fun y => B (f y))

theorem Platform.scene (h : Platform s B) : Scene s B := h id (Computes.source s)

theorem Platform.lift (h : Platform s B) {Y : Type} {v : Y → Word} (f : Y → Ω)
    (w : Computes v (fun y => s (f y))) : Platform v (fun y => B (f y)) :=
  fun g a => h (fun z => f (g z)) (w.lift g a)

theorem Platform.size (h : Platform s B) (a : TileCode s (I:=I) i) :
    Count s (fun x => (page (B x) (i x)).outline.n (head (B x) (i x)) + 1) :=
  (h.scene.whole i a).shape.size

#print axioms Platform.size
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
