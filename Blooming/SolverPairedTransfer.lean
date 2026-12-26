import SolverPairedScene
import SolverPairedEnds

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
  {i j : ∀ x, Tile (I x)}
  {k : ∀ x, (page (B x) (i x)).original.Edge}

abbrev Solved (s : Ω → Word) (B : ∀ x, Model (I x)) (i : ∀ x, Tile (I x))
    (k : ∀ x, (page (B x) (i x)).original.Edge) :=
  Resolve s (fun x => page (B x) (i x)) (fun x => head (B x) (i x)) k

theorem Whole.angle (u : Whole s B i) : Angle s (fun x => ((B x).A.build.joint (i x)).start) :=
  (Disk.joint (B:=B) (i:=i) u.disk).phase

theorem Whole.corner (u : Whole s B i) (w : RawCode s B i k) (b : Bool) :
    Spatial s (fun x => ((B x).A.build.panel (i x)).corner (k x) b) :=
  folded_corner (t:=i) (fun x => (B x).A) w u.disk.chart u.shape u.disk.sheet u.path b

namespace Scene
variable (h : Scene s B) (a : TileCode s (I:=I) i) (c : TileCode s (I:=I) j)
    (e : ∀ x, (B x).Z.link (i x) (j x))
include h a c

theorem near (b : Bool) :
    Solved s B i (fun x => ((B x).A.build.pair _ _ (e x)).near b) :=
  Resolve.adjacent (h.join i j a c e).1 (h.whole i a).disk.chart (h.whole i a).shape b

theorem far (b : Bool) :
    Solved s B j (fun x => ((B x).A.build.pair _ _ (e x)).far b) := by
  obtain ⟨p,q⟩ := h.join i j a c e
  have v := h.whole j c
  have d := end_read (fun x => (B x).A.build.pair _ _ (e x)) b
    ((h.whole i a).corner p b) (v.corner q)
  exact Resolve.angled q v.disk.chart v.shape d

theorem transfer (b : Bool) :
    Transfer s (fun x => ((B x).A.build.pair _ _ (e x)).transmit b) := by
  obtain ⟨p,q⟩ := h.join i j a c e
  have u := h.whole i a
  have v := h.whole j c
  exact ⟨(p.line u.disk.chart u.shape).toNormal,
    ((h.near (i:=i) (j:=j) a c e b).line u.disk.chart u.shape).toNormal,
    (q.line v.disk.chart v.shape).toNormal,
    ((h.far (i:=i) (j:=j) a c e b).line v.disk.chart v.shape).toNormal,
    v.angle⟩

#print axioms near
#print axioms far
#print axioms transfer
end Scene
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
