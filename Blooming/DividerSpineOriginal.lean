import DividerSpineBridge
import DividerMotionPair
import PolygonOrthoBasis

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary SaddlePolygon.Ortho
open SaddleShell (Placement mix3 UnitRange)
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

structure Sheet where
  region : Set Point
  outline : Outline region
  chart : Chart
  frame : Placement

namespace Sheet
variable (A : Sheet)

def world (z : Point) := A.frame.f ((A.chart.f z).1,(A.chart.f z).2,0)

def original : Original where
  region := A.chart.f '' A.region
  polygon := A.chart.convert A.outline
  start := A.chart.vert A.outline (Classical.choice A.outline.inhabited)
  frame := A.frame

theorem count : A.original.polygon.verts.card = A.outline.verts.card :=
  A.chart.size A.outline

theorem front (X : SaddleShell.Point) :
    X ∈ A.original.front ↔ ∃ z ∈ A.region, A.world z = X := by
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,rfl⟩

theorem world_mix (a b : Point) (t : ℝ) :
    A.world (Ortho.mix a b t) = mix3 (A.world a) (A.world b) t := by
  unfold world
  rw [A.chart.affine,← A.frame.affine]
  simp [Ortho.mix,mix3]

def number (i : A.outline.Vertex) : A.original.Edge :=
  (A.original.polygon.labels A.original.start).symm (A.chart.start A.outline i)

theorem trace (i : A.outline.Vertex) (t : ℝ) :
    A.original.seg (A.number i) (A.chart.param t) =
      mix3 (A.world i.val) (A.world (A.outline.next i).val) t := by
  rw [← A.world_mix,Original.seg,Original.corner,Original.corner]
  have e : A.original.polygon.labels A.original.start (A.number i) =
      A.chart.start A.outline i :=
    (A.original.polygon.labels A.original.start).apply_symm_apply _
  simp only [Bool.false_eq_true,ite_false,ite_true,Outline.labels_next,e]
  change mix3 (A.frame.f _) (A.frame.f _) _ = _
  rw [← A.frame.affine]
  unfold world
  have h := A.chart.segment A.outline i t
  rw [← h]
  simp [mix3,Ortho.mix,original]

theorem foot (i : A.outline.Vertex) (X : SaddleShell.Point) :
    X ∈ A.original.foot (A.number i) ↔ ∃ t ∈ UnitRange,
      mix3 (A.world i.val) (A.world (A.outline.next i).val) t = X := by
  rw [A.original.foot_iff]
  have covers (u : ℝ) (hu : u ∈ UnitRange) : A.chart.param u ∈ UnitRange := by
    unfold Chart.param
    split
    · exact hu
    · constructor <;> linarith only [hu.1,hu.2]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨A.chart.param u,covers u hu,?_⟩
    rw [← A.trace]
    unfold Chart.param
    split <;> simp
  · rintro ⟨u,hu,rfl⟩
    exact ⟨A.chart.param u,covers u hu,A.trace i u⟩

theorem side {a b : Point} (h : Consecutive A.outline a b) :
    ∃ i : A.original.Edge, ∀ X, X ∈ A.original.foot i ↔
      ∃ t ∈ UnitRange, mix3 (A.world a) (A.world b) t = X := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨A.number i,A.foot i⟩

#print axioms side
end Sheet
end FreeNet.Distributed.DividerSpine
