import GateShellNet
import GateGeo
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Shell
open SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FreeNet.Distributed.DividerTree (Panel Support)
open FreeNet.Distributed.DividerTree.Slabs (Edges Actual)
open scoped Classical
set_option maxHeartbeats 620000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open FreeNet.Distributed.Twelve (Tile)
open PairedInteger.Strip.Topology
open SaddleShell.ActualFaces
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t} (B : Archive T)
  {i j : B.X.layout.Face} {p q : Point}


theorem move_rigid (i : B.X.layout.Face) : IsRigid (B.X.polygon i) (B.X.net i) :=
  fun _ hp _ hq => B.X.net_rigid hp hq

theorem developed_in (i : B.X.layout.Face) :
    sheet B.corners true i ⊆ B.X.net i '' B.X.polygon i := by
  apply convexHull_min
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨v.1,B.corner_point hv,(B.pair.mp hv).2.symm⟩
  rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩ a b ha hb h
  have hz := (B.X.faces B.physical i).1 hp hq ha hb h
  exact ⟨_,hz,weighted (move_rigid B i) hp hq h hz⟩

theorem developed_corner (x : IsCorner (B.X.polygon i) p)
    (y : IsCorner (B.X.polygon j) p) (e : B.X.net i p = B.X.net j p) :
    B.X.net i p ∈ points B.corners true i ∩ points B.corners true j :=
  ⟨⟨(p,_),B.pair.mpr ⟨x,rfl⟩,rfl⟩,⟨(p,_),B.pair.mpr ⟨y,rfl⟩,e.symm⟩⟩

theorem developed_edge (a : B.X.layout.Adj i j) (hp : p ∈ B.X.polygon i)
    (hq : p ∈ B.X.polygon j) :
    B.X.net i p ∈ convexHull ℝ (points B.corners true i ∩ points B.corners true j) := by
  have n : i ≠ j := by rintro rfl; exact B.X.layout.loopless _ a
  have l : touch B.X.polygon i j := by
    obtain ⟨p,q,n,eq⟩ := (B.X.retained B.physical B.folded a).1
    rw [touch,eq]
    exact fun f => n (f (Actual.edge_endpoints p q).1 (Actual.edge_endpoints p q).2)
  have edge {x : Point} (c : IsCorner (B.X.polygon i) x) (d : IsCorner (B.X.polygon j) x) :
      B.X.net i x ∈ convexHull ℝ (points B.corners true i ∩ points B.corners true j) :=
    subset_convexHull ℝ _ (developed_corner B c d
      ((B.X.net_exact B.folded B.flat c.1 d.1).mpr ⟨rfl,B.X.kept a c.1 d.1⟩))
  rcases (B.X.incidence B.physical B.folded n).2.2 with e|⟨p,e,_⟩|⟨P,Q,_,e,c,d,g,h,_⟩
  · exact (l (by rw [e];exact Set.subsingleton_empty)).elim
  · exact (l (by rw [e];exact Set.subsingleton_singleton)).elim
  have b : p ∈ B.X.polygon i ∩ B.X.polygon j := ⟨hp,hq⟩
  rw [e] at b
  obtain ⟨u,hu,rfl⟩ := b
  have one : (1-u)+u = 1 := sub_add_cancel _ _
  change B.X.net i ((1-u) • P + u • Q) ∈ _
  rw [weighted (move_rigid B i) c.1 d.1 one hp]
  exact convex_convexHull ℝ _ (edge c g) (edge d h) (sub_nonneg.mpr hu.2) hu.1 one

theorem geo : Geo B.corners where
  planar i := by rw [B.whole];exact (B.X.faces B.physical i).2.1
  three i := by rw [B.whole];exact (B.X.faces B.physical i).2.2.1
  extreme := by
    rintro i _ ⟨v,hv,rfl⟩
    rw [B.whole]
    exact (B.pair.mp hv).1
  rigid := by
    intro i p hp q hq
    rw [(B.pair.mp hp).2,(B.pair.mp hq).2]
    exact (B.X.net_rigid (B.corner_point hp) (B.corner_point hq)).symm
  exactJoint i j n := by
    rw [B.whole,B.whole]
    exact B.X.incidence B.physical B.folded n
  nonflat i j n := by
    rw [B.whole,B.whole]
    exact B.X.genuine B.physical B.folded n
  developed := by
    rintro i j n _ ⟨h,k⟩
    obtain ⟨p,hp,rfl⟩ := developed_in B i h
    obtain ⟨q,hq,e⟩ := developed_in B j k
    obtain ⟨rfl,l⟩ := (B.X.net_exact B.folded B.flat hp hq).mp e.symm
    by_cases a : B.X.layout.Adj i j
    · exact developed_edge B a hp hq
    exact subset_convexHull ℝ _ (developed_corner B
      (B.X.linked_corner B.physical B.folded n a hp l)
      (B.X.linked_corner B.physical B.folded n.symm (fun e => a (Or.symm e)) hq (B.X.labels.sym l))
      e.symm)

#print axioms geo
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
