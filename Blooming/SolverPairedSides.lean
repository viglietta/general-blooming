import SolverPairedOrientation
import SolverShellShiftShape

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddlePolygon SaddlePolygon.Ortho SaddlePolygon.Boundary
open DividerSpine (Sheet)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

theorem edge_tag (A : Sheet) : Function.Bijective A.number := by
  have e : Function.Bijective A.outline.next := by
    refine ⟨?_,fun i => ⟨A.outline.prev i,A.outline.next_prev i⟩⟩
    intro i j h
    simpa only [A.outline.prev_next] using congrArg A.outline.prev h
  have c : Function.Bijective (A.chart.start A.outline) := by
    have u := And.intro (A.chart.faithful A.outline) (A.chart.onto A.outline)
    by_cases h : 0 < A.chart.det
    · have a : A.chart.start A.outline = A.chart.vert A.outline := by
        funext i; rw [Chart.start,ite_eq_left h]
      rw [a]
      exact u
    · have a : A.chart.start A.outline = (A.chart.vert A.outline) ∘ A.outline.next := by
        funext i; rw [Chart.start,ite_eq_right h]; rfl
      rw [a]
      exact Function.Bijective.comp u e
  exact (A.original.polygon.labels A.original.start).symm.bijective.comp c

variable {Ω : Type} {s : Ω → Word} {K : Ω → Set Point}
  {P : ∀ x, Outline (K x)} {i : ∀ x, (P x).Vertex}

theorem line_data (g : ∀ x, (P x).Vertex → ℝ)
    (p : PointData s (fun x => (i x).val))
    (q : PointData s (fun x => ((P x).next (i x)).val))
    (h : Scalar s (fun x => g x (i x))) :
    SideData s (fun x => (P x).side (g x) (i x)) := by
  have a := q.snd.sub p.snd
  have b := p.fst.sub q.fst
  have d := (((q.fst.sub p.fst).pow 2).add (a.pow 2)).sqrt
  exact ⟨⟨a.div d,b.div d⟩,((a.mul p.fst).add (b.mul p.snd)).div d,h⟩

variable {A : Ω → Sheet} {v : ∀ x, (A x).outline.Vertex}

theorem sheet_side (c : ChartData s (fun x => (A x).chart))
    (p : PointData s (fun x => (v x).val))
    (q : PointData s (fun x => ((A x).outline.next (v x)).val)) :
    SideData s (fun x => (A x).original.side ((A x).number (v x))) := by
  have e (x) : (A x).original.side ((A x).number (v x)) =
      ((A x).chart.convert (A x).outline).side 0 ((A x).chart.start (A x).outline (v x)) := by
    unfold SaddleShell.DividerMotion.Original.side Outline.namedSide Sheet.number
    exact congrArg ((A x).original.polygon.side 0)
      (((A x).original.polygon.labels (A x).original.start).apply_symm_apply
        ((A x).chart.start (A x).outline (v x)))
  simp only [e]
  exact line_data (P:=fun x => (A x).chart.convert (A x).outline)
    (i:=fun x => (A x).chart.start (A x).outline (v x)) (fun _ => 0)
    (c.origin (P:=fun x => (A x).outline) (i:=v) p q)
    (c.endpoint (P:=fun x => (A x).outline) (i:=v) p q) (Scalar.zero s)

theorem line_read (c : ChartData s (fun x => (A x).chart))
    (h : ShapeData s (fun x => (A x).outline) v)
    (j : ∀ x, (A x).outline.Index (v x)) (w : Count s (fun x => (j x).val)) :
    SideData s (fun x => (A x).original.side
      ((A x).number ((A x).outline.labels (v x) (j x)))) := by
  have q := h.readNext j w
  simp only [Outline.labels_next] at q
  exact sheet_side (A:=A) (v:=fun x => (A x).outline.labels (v x) (j x)) c
    (h.read j w) q

#print axioms edge_tag
#print axioms line_read
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
