import GateShell
import StripArchive
import DividerPhaseCornerEdges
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


theorem corners_iff (i : B.X.layout.Face) (p : Point) :
    p ∈ corners B.corners i ↔ IsCorner (B.X.polygon i) p := by
  rw [corners,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (B.pair.mp hv).1
  exact fun h => ⟨(p,B.X.net i p),B.pair.mpr ⟨h,rfl⟩,rfl⟩

theorem patch_target (h : p ∈ targets B.corners i) :
    ((B.X.dock.frame p).1,(B.X.dock.frame p).2.2) ∈ B.X.patch i := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  refine ⟨v.1,B.corner_point hv,?_⟩
  rw [(B.pair.mp hv).2]
  rfl

theorem frame_target (h : p ∈ targets B.corners i) :
    (B.X.dock.frame p).2.1 = 0 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
  rw [(B.pair.mp hv).2]
  exact B.X.flat B.flat (B.corner_point hv)

theorem retained_target (a : B.X.layout.Adj i j)
    (x : IsCorner (B.X.polygon i) p) (y : IsCorner (B.X.polygon j) p) :
    B.X.net i p ∈ targets B.corners i ∩ targets B.corners j := by
  have e := (B.X.net_exact B.folded B.flat x.1 y.1).mpr ⟨rfl,B.X.kept a x.1 y.1⟩
  exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨(p,_),B.pair.mpr ⟨x,rfl⟩,rfl⟩,
    Finset.mem_image.mpr ⟨(p,_),B.pair.mpr ⟨y,rfl⟩,e.symm⟩⟩

theorem retained_hinge : hinge B.corners i j ↔ B.X.layout.Adj i j := by
  constructor
  · rintro ⟨n,u⟩
    by_contra na
    obtain ⟨p,hp,q,hq,k⟩ := Finset.one_lt_card.mp u
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hp
    obtain ⟨c,d⟩ := Finset.mem_inter.mp hq
    have eq := B.X.single_corner B.physical B.folded B.flat n na
      ⟨patch_target B a,patch_target B b⟩ ⟨patch_target B c,patch_target B d⟩
    exact k (B.X.dock.frame.injective (Prod.ext (Prod.mk.inj eq).1
      (Prod.ext ((frame_target B a).trans (frame_target B c).symm) (Prod.mk.inj eq).2)))
  intro a
  have n : i ≠ j := by rintro rfl; exact B.X.layout.loopless _ a
  have l : touch B.X.polygon i j := by
    obtain ⟨p,q,n,eq⟩ := (B.X.retained B.physical B.folded a).1
    rw [touch,eq]
    exact fun f => n (f (Actual.edge_endpoints p q).1 (Actual.edge_endpoints p q).2)
  rcases (B.X.incidence B.physical B.folded n).2.2 with e|⟨p,e,_⟩|⟨p,q,k,_,c,d,g,h,_⟩
  · exact (l (by rw [e];exact Set.subsingleton_empty)).elim
  · exact (l (by rw [e];exact Set.subsingleton_singleton)).elim
  exact ⟨n,Finset.one_lt_card.mpr ⟨_,retained_target B a c g,_,retained_target B a d h,
    fun e => k ((B.X.net_exact B.folded B.flat c.1 d.1).mp e).1⟩⟩

theorem net : Net B.corners := by
  have e : hinge B.corners = B.X.layout.Adj :=
    funext fun i => funext fun j => propext (retained_hinge B)
  refine ⟨by rw [e]; exact B.net.tree.paths,by rw [e]; exact B.X.layout.backtrack,?_⟩
  intro i j p h q k u
  have w : B.X.net i p.1 = B.X.net j q.1 := (B.pair.mp h).2.symm.trans (u.trans (B.pair.mp k).2)
  obtain ⟨a,b⟩ := (B.X.net_exact B.folded B.flat (B.corner_point h) (B.corner_point k)).mp w
  refine ⟨Prod.ext a u,?_⟩
  have c : ∃ i, IsCorner (B.X.polygon i) p.1 := ⟨_,(B.pair.mp h).1⟩
  have y (d) (f : B.X.labels.contains p.1 d) (l : B.X.labels.linked p.1 i d) : p ∈ B.corners d := by
    have g := (B.X.contains p.1 d).mpr f
    exact B.pair.mpr ⟨B.X.incident_corner B.physical B.folded c d g,
      (B.pair.mp h).2.trans ((B.X.net_exact B.folded B.flat (B.corner_point h) g).mpr ⟨rfl,l⟩)⟩
  clear k w
  induction b with
  | refl => exact .refl
  | @tail j z ij jz ih =>
    exact ih.tail ⟨(retained_hinge B).mpr jz.1,y j jz.2.1 ij,y z jz.2.2 (ij.tail jz)⟩

#print axioms net
end ContinuousBlooming.Drawings.Integer.Gate.Shell
end
