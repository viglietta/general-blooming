import ChartSphereIff
import GateDrawing

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

open ContinuousBlooming.Drawings.Integer

theorem Cells.spherical {α : Type} [Fintype α] {D : Data α} (H : Cells D)
    (L : Links D) (N : Net D) (s : Sphere D) :
    Nonempty (Metric.sphere (0 : Point) 1 ≃ₜ (⋃ i, polygon D i)) := by
  have nonempty : Nonempty α := by
    by_contra h
    let _ : IsEmpty α := ⟨fun a => h ⟨a⟩⟩
    have bad := s.euler
    simp [nodes] at bad
  exact (H.flag_chart L N).sphere (H.atlas L N s)

theorem Cells.euler_iff {α : Type} [Fintype α] {D : Data α} (H : Cells D)
    (L : Links D) (N : Net D) :
    2 * ((nodes D).card + Fintype.card α) = ∑ i, (Gate.corners D i).card + 4 ↔
    Nonempty (UnitSphere ≃ₜ (⋃ i, polygon D i)) := by
  by_cases ne : Nonempty α
  · exact (H.count_iff L N).trans ((H.flag_chart L N).sphere_iff (H.core L N)).symm
  have : IsEmpty α := ⟨fun a => ne ⟨a⟩⟩
  refine iff_of_false (by simp [nodes]) ?_
  rintro ⟨f⟩
  have p := (f ⟨(1,0,0), by norm_num [UnitSphere]⟩).property
  exact (mem_iUnion.mp p).elim (fun i _ => ne ⟨i⟩)

theorem Cells.sphere_iff {α : Type} [Fintype α] {D : Data α} (H : Cells D)
    (L : Links D) (N : Net D) :
    Sphere D ↔ Nonempty (UnitSphere ≃ₜ (⋃ i, polygon D i)) := by
  rw [← H.euler_iff L N]
  exact ⟨fun s => s.euler, fun e => ⟨H.closed.twice, H.closed.pairs, e⟩⟩

theorem accepted_sphere {m : Model} {f : File} (H : Legal m f) :
    Nonempty (Metric.sphere (0 : Point) 1 ≃ₜ (⋃ i, polygon (Triangles.solid f) i)) :=
  (of_gate H.faces H.closed).spherical H.links H.net H.closed

theorem welded_sphere {f : File} (H : Welded.Valid f) :
    Nonempty (Metric.sphere (0 : Point) 1 ≃ₜ (⋃ i, polygon (Triangles.solid f) i)) :=
  (of_welded H).spherical H.links H.net H.closed

open Triangles (solid)
open SaddleShell.DividerMotion

structure GeometricLegal (m : Model) (f : File) : Prop where
  listed : ∀ d, rowOK m f d
  faces : Surface (solid f)
  closed : LocalClosed (solid f)
  links : Links (solid f)
  net : Net (solid f)
  spherical : Nonempty (UnitSphere ≃ₜ (⋃ i, polygon (solid f) i))

theorem legal_iff (m : Model) (f : File) : Legal m f ↔ GeometricLegal m f := by
  constructor
  · intro h
    exact ⟨h.listed, h.faces, .of_sphere h.closed, h.links, h.net, roundSphere (accepted_sphere h)⟩
  intro h
  exact ⟨h.listed, h.faces, ((of_local h.faces h.closed).sphere_iff h.links h.net).mpr h.spherical,
    h.links, h.net⟩

structure GeometricWelded (f : File) : Prop where
  listed : ∀ d, rowOK .general f d
  cells : ∀ d, localCell (solid f) d
  exactJoint : ∀ d e, d ≠ e → CommonFace (polygon (solid f) d) (polygon (solid f) e)
  developed : ∀ d e, d ≠ e → sheet (solid f) true d ∩ sheet (solid f) true e ⊆
    convexHull ℝ (points (solid f) true d ∩ points (solid f) true e)
  welded : ∀ d e, Welded.seam f d e → Welded.retained f d e
  closed : LocalClosed (solid f)
  links : Links (solid f)
  net : Net (solid f)
  spherical : Nonempty (UnitSphere ≃ₜ (⋃ i, polygon (solid f) i))

theorem welded_iff (f : File) : Welded.Valid f ↔ GeometricWelded f := by
  constructor
  · intro h
    exact ⟨h.listed, h.cells, h.exactJoint, h.developed, h.welded, .of_sphere h.closed,
      h.links, h.net, roundSphere (welded_sphere h)⟩
  intro h
  have c : Cells (solid f) := ⟨h.cells, h.exactJoint, h.closed⟩
  exact ⟨h.listed, h.cells, h.exactJoint, h.developed, h.welded,
    (c.sphere_iff h.links h.net).mpr h.spherical, h.links, h.net⟩

end SurfaceExact.Polygon
