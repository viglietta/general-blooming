import StripTopologyEmit
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 95000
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
namespace Reader
open Pattern.Coating (zeroSlot)
variable (w : Reader s H)
include w

theorem face {b : X → Bool} (t : Computes s (fun x => Serial.code (i x)))
    (r : Computes s (fun x => [b x])) :
    Computes s (fun x => rows ((H x).face (b x) (i x))) := by
  let c := Serial.labels (fun x => Fin (sideCount (I x) (i x)))
  have p := (w.weaken c).cap (i:=fun y : Σ x, Fin (sideCount (I x) (i x)) => i y.1) (v:=fun y : Σ x, Fin (sideCount (I x) (i x)) => y.2)
    (b:=fun y : Σ x, Fin (sideCount (I x) (i x)) => b y.1) (t.weaken c) (Computes.inner s c) (r.weaken c)
  have d := encodeMap (c:=c) (l:=fun x => List.finRange (sideCount (I x) (i x)))
    (fun x v => ecode ((H x).emit (i x) (zeroSlot _) v false (b x)))
    (Read.edges (i:=i) w.source t).words p
  apply d.change
  intro x
  simp only [rows,pack,Pattern.Coating.face,List.ofFn_eq_map,List.map_map,Function.comp_def]

theorem border (t : Computes s (fun x => Serial.code (i x))) (p : Tally s (fun x => (v x).val))
    (u : ∀ x, Free (I x) (i x) (v x).val) :
    Computes s (fun x => rows ((H x).border (i x) (v x))) := by
  have a := w.wall (i:=i) (e:=v) (v:=v) t p u p
  have q := Read.next (e:=v) (w.source.size (t:=i) t) p
  have b := w.wall (i:=i) (e:=v) (v:=fun x => step (v x)) t p u q
  exact (a false).pair ((b false).pair ((b true).pair ((a true).pair (Computes.const s []))))

theorem record {l : ∀ x, Name (I x)} (t : Computes s (fun x => Serial.code (l x))) :
    Computes s (fun x => rows ((H x).record (l x))) := by
  let a := Serial.labels (fun x => Bool × Tile (I x))
  let b := Serial.labels (fun x => FreeSlot (I x))
  have h := Computes.inner s a
  have g := Computes.inner s b
  exact Serial.readSum (A:=fun x => Bool × Tile (I x)) (B:=fun x => FreeSlot (I x)) (v:=l)
    t (fun x q => rows ((H x).record q))
    ((w.weaken a).face (i:=fun y : Σ x, Bool × Tile (I x) => y.2.2) (b:=fun y : Σ x, Bool × Tile (I x) => y.2.1) h.snd h.fst)
    ((w.weaken b).border (i:=fun y : Σ x, FreeSlot (I x) => y.2.1) (v:=fun y : Σ x, FreeSlot (I x) => y.2.2.val) g.fst g.snd
      (fun y => y.2.2.property))

theorem file : Computes s (fun x => PairedInteger.mesh (H x).file) := by
  let a := Serial.labels (fun x => Name (I x))
  have g : Serial.Listed s (fun x => Name (I x)) :=
    ((Serial.Listed.bool s).prod (Serial.tiles w.source)).sum (Read.freeSlots w.source)
  have h := (w.weaken a).record (l:=fun y : Σ x, Name (I x) => y.2) (Computes.inner s a)
  have u := encodeMap (c:=a) (l:=fun x => names (I x)) (fun x q => rows ((H x).record q))
    g.words h
  apply u.change
  intro x
  simp only [PairedInteger.mesh,pack,Pattern.Coating.file,List.map_map,Function.comp_def]

theorem output : Computes s (fun x => ContinuousBlooming.Drawings.Integer.code (H x).output) := by
  apply (clear_mesh (m:=fun x => (H x).file) w.file).change
  intro x
  exact (ContinuousBlooming.Drawings.Integer.code_ofMesh _).symm

#print axioms output
end Reader
end PairedInteger.Strip.Topology
end
