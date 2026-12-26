import SolverPairedCharges
import SolverPairedMatrices
import SolverPairedDescent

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

private theorem offset_line {ι : Ω → Type} (R : ∀ x, Blueprint (ι x))
    (v : ∀ x, ι x) (e : ∀ x, ((R x).panel (v x)).Edge) (μ : Ω → ℝ)
    (t : SideData s (fun x => ((R x).panel (v x)).side (e x)))
    (u : Scalar s (fun x => (R x).value (μ x) (v x) (e x))) :
    SideData s (fun x => (R x).K (μ x) (v x) (e x)) :=
  ⟨⟨t.a,t.b⟩,t.h,u.change (fun x => ((R x).eval (μ x) (v x) (e x)).symm)⟩

namespace Platform
variable (h : Platform s B) (a : TileCode s (I:=I) i)
include h a

theorem memory :
    VectorData s (fun x => Rim.memory (B x).A.build (B x).μ (i x)) := by
  let t := Serial.labels (fun x => Tile (I x))
  have d : Platform (Computes.extend s t) (fun y => B y.1) :=
    h.lift Sigma.fst (Computes.outer s t)
  exact Rim.descend (j:=i) (μ:=fun x => (B x).μ) (c:=t)
    (fun x => (B x).A) (h.scene.whole i a).back
    (d.advance_data (i:=fun y => y.2) (Computes.inner s t))

theorem adjust (d : RawCode s B i k) :
    Scalar s (fun x => (B x).A.build.value (B x).μ (i x) (k x)) := by
  let P := fun x => (B x).A.build.hinge (i x) (k x) = none
  apply Scalar.split (P:=P) (h.free (i:=i) a d).run
  · let f : Subtype P → Ω := Subtype.val
    have g := Computes.source (fun y => s (f y))
    have H : Platform (fun y => s (f y)) (fun y => B (f y)) := h.lift f g
    have t := a.lift f g
    have w := H.weights (i:=fun y => i (f y)) t (d.lift f g).resolve
    exact w.free H.scene.params.scale (H.memory (i:=fun y => i (f y)) t) (fun y => y.2)
  · let f : {x // ¬P x} → Ω := Subtype.val
    have g := Computes.source (fun y => s (f y))
    have H : Platform (fun y => s (f y)) (fun y => B (f y)) := h.lift f g
    exact H.charged (i:=fun y => i (f y)) (a.lift f g)
      (d.lift f g) (fun y => y.2)

theorem shifted (d : RawCode s B i k) :
    SideData s (fun x => ((B x).g.tree.plate (i x)).K (k x)) := by
  have v := h.scene.whole i a
  have t := d.line v.disk.chart v.shape
  refine offset_line (ι:=fun x => Tile (I x)) (fun x => (B x).A.build)
    i k (fun x => (B x).μ) ?_ (h.adjust (i:=i) (k:=k) a d)
  have e (x) : ((B x).A.build.panel (i x)).side (k x) =
      (page (B x) (i x)).original.side (k x) := rfl
  simp only [e]
  exact t

theorem shifted_neighbor (d : RawCode s B i k) (b : Bool) :
    SideData s (fun x => ((B x).g.tree.plate (i x)).K
      ((page (B x) (i x)).original.angle (k x) b)) := by
  have v := h.scene.whole i a
  exact (Resolve.adjacent d v.disk.chart v.shape b).sides
    (fun x => ((B x).g.tree.plate (i x)).K) (fun j u => h.shifted (i:=i) (k:=j) a u)

#print axioms adjust
#print axioms shifted_neighbor
end Platform
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
