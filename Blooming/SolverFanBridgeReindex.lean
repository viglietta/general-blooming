import SolverFanBridgeIntrinsic

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Blade.Joint (Corner starts)
open Deform (Gap)
open Growth.Cover (hinges)
open Relation
open FanSample.Deck (vertices)
open Output (data)
variable {n : ℕ} {I : SingleCut.Instance n} {q : Casing.Site I → Point}
    {f g : Skin I → Face} {D : Type}

namespace Drawing
variable {E : Type} {F : FiniteDrawing.Data D} {G : FiniteDrawing.Data E} (z : Same F G)
include z

theorem sameStart (i : D) : starts F i = starts G (z.labels i) := by
  rw [starts,starts,z.records]

theorem sameStop (i : D) : stops F i = stops G (z.labels i) := by
  rw [stops,stops,z.records]

theorem sameOutline (i : D) : outline F i = outline G (z.labels i) := by
  rw [outline,outline,sameStop z]

theorem sameEdge (i j : D) : adjacent F i j ↔ adjacent G (z.labels i) (z.labels j) := by
  simp only [adjacent,sameOutline z,ne_eq,Equiv.apply_eq_iff_eq]

theorem samePin (p : Point × Point) (i j : D) :
    attached F p i j ↔ attached G p (z.labels i) (z.labels j) := by
  rw [attached,attached,sameEdge z,z.records,z.records]

theorem reindex (w : Genuine G) : Genuine F := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have e : (⋃ i, polygon F i) = ⋃ j, polygon G j := by
      simp only [z.polygon_eq]
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · exact fun ⟨i,h⟩ => ⟨_,h⟩
      rintro ⟨i,h⟩
      obtain ⟨j,rfl⟩ := z.labels.surjective i
      exact ⟨j,h⟩
    exact e.symm ▸ w.ball
  · intro i
    rw [sameStart z]
    exact w.three _
  · intro i j
    simp only [z.polygon_eq,sameStart z]
    exact w.original _ _
  · intro i j h
    rw [sameStart z,sameStart z] at h
    exact z.labels.injective (w.distinct h)
  · intro i j h
    simp only [sameStart z]
    exact w.noncoplanar _ _ (z.labels.injective.ne h)
  · obtain ⟨P,k⟩ := w.rigid
    refine ⟨P ∘ z.labels,?_⟩
    intro i p h
    rw [z.records] at h
    exact k _ _ h
  · obtain ⟨n,c,l,p⟩ := w.plane
    refine ⟨n,c,l,fun i => ?_⟩
    rw [sameStop z]
    exact p _
  · intro i j
    simp only [sameOutline z,sameStop z]
    exact w.developed _ _
  · intro i j
    have t := walk (T:=adjacent F) z.flip.labels (fun h => (sameEdge z.flip _ _).mp h)
      (w.connected (z.labels i) (z.labels j))
    simpa only [Same.flip,Equiv.symm_apply_apply] using t
  · intro k h
    obtain ⟨i,e⟩ := w.acyclic (z.labels ∘ k) (fun j => (sameEdge z _ _).mp (h j))
    exact ⟨i,z.labels.injective e⟩
  intro i j p a q b e
  rw [z.records] at a b
  obtain ⟨u,r⟩ := w.pins _ _ p a q b e
  have t := walk (T:=attached F p) z.flip.labels (fun v => (samePin z.flip p _ _).mp v) r
  exact ⟨u,by simpa only [Same.flip,Equiv.symm_apply_apply] using t⟩

#print axioms reindex
end Drawing
end TriangleTree.SmallTest
