import SolverPairedRaw
import SolverPairedCharts
import SolverPairedRoute

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open DividerSpine (Sheet)
open SaddlePolygon.Boundary
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

def corner2 (A : Original) (k : A.Edge) (b : Bool) :=
  (A.polygon.labels A.start (if b then k+1 else k)).val

theorem vertex2 (A : Sheet) (u : A.outline.Vertex) (b : Bool) :
    corner2 A.original (A.number u) b =
      if b then ((A.chart.convert A.outline).next (A.chart.start A.outline u)).val
      else (A.chart.start A.outline u).val := by
  have e : A.original.polygon.labels A.original.start (A.number u) =
      A.chart.start A.outline u :=
    (A.original.polygon.labels A.original.start).apply_symm_apply _
  cases b <;> simp only [corner2,Bool.false_eq_true,ite_false,ite_true,Outline.labels_next,e]
  rfl

variable {Ω : Type} {s : Ω → Word} {A : Ω → Sheet}
  {v : ∀ x, (A x).outline.Vertex} {k : ∀ x, (A x).original.Edge}

theorem Read.local_point (a : Read s A v k) (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v) (b : Bool) :
    PointData s (fun x => corner2 (A x).original (k x) b) := by
  let j := fun x => (index (A x) (v x)).symm (k x)
  let i := fun x => (A x).outline.labels (v x) (j x)
  have e (x) := vertex2 (A x) (i x) b
  have t (x) : (A x).number (i x) = k x := (index (A x) (v x)).apply_symm_apply (k x)
  simp only [t] at e
  simp only [e]
  have q := h.readNext j a
  simp only [Outline.labels_next] at q
  cases b
  · exact c.origin (P:=fun x => (A x).outline) (i:=i) (h.read j a) q
  · exact c.endpoint (P:=fun x => (A x).outline) (i:=i) (h.read j a) q

variable {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r D : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {S : ∀ x, Twelve.Scale (I x) (r x) (D x)}
  {t : ∀ x, Tile (I x)}

abbrev sheet {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I)
    (S : Twelve.Scale I r D) (i : Tile I) := Z.sheet S (Front.finish Z S) i

theorem folded_corner (J : ∀ x, (Z x).Joints (S x))
    {o : ∀ x, (sheet (Z x) (S x) (t x)).outline.Vertex}
    {j : ∀ x, (sheet (Z x) (S x) (t x)).original.Edge}
    (a : Read s (fun x => sheet (Z x) (S x) (t x)) o j)
    (c : ChartData s (fun x => (sheet (Z x) (S x) (t x)).chart))
    (h : ShapeData s (fun x => (sheet (Z x) (S x) (t x)).outline) o)
    (u : FrameData s (fun x => sheetFrame (Z x) (S x) (t x)))
    (p : Route s Z (fun x => (J x).get) t) (b : Bool) :
    Spatial s (fun x => ((J x).build.panel (t x)).corner (j x) b) := by
  let v := fun x => corner2 (sheet (Z x) (S x) (t x)).original (j x) b
  have w := a.local_point c h b
  have y : Spatial s (fun x => ((v x).1,(v x).2,0)) := ⟨w.fst,w.snd,Scalar.zero s⟩
  exact p.folded (nominal_read (Z:=Z) (S:=S) (i:=t) u y)

#print axioms Read.local_point
#print axioms folded_corner
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
