import DividerMotionStencil

noncomputable section
namespace SaddleShell.DividerMotion
open Set Metric
open scoped Classical
variable {ι : Type} [Fintype ι] {i j : ι} {R : Blueprint ι}
  {μ η δ u p : ℝ} {P Q : Point}

def empty : Ports Empty := ⟨Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,
  fun i => i.elim,fun i => i.elim⟩

theorem empty_body : empty.body = box3 := by
  ext P
  have h : empty.roof P.1 = 1 := by simp [Ports.roof]
  rw [Ports.body,mem_ofPred_eq,h]
  rfl

theorem empty_skin : empty.exterior = boxSurface := by
  ext P
  simp [Ports.exterior,empty_body,Ports.roof,boxSurface]

namespace Cap
variable (C : Cap)

def lower (P : Point) := Function.invFunOn C.warp box3 P
theorem lower_eq (hp : P ∈ C.body) : C.lower P ∈ box3 ∧ C.warp (C.lower P) = P :=
  Function.invFunOn_pos (by rw [← C.image] at hp; exact hp)

theorem skin_iff (hp : P ∈ box3) : P ∈ boxSurface ↔ C.warp P ∈ C.skin := by
  rw [← C.skin_image]
  refine ⟨fun h => ⟨P,h,rfl⟩,?_⟩
  rintro ⟨Q,hq,e⟩
  exact (C.inj hq.1 hp e) ▸ hq

def pre (D : Set Point) := box3 ∩ C.warp ⁻¹' D

theorem pre_bij {D : Set Point} (h : D ⊆ C.body) : BijOn C.warp (C.pre D) D := by
  refine ⟨fun _ hp => hp.2,C.inj.mono inter_subset_left,?_⟩
  intro Q hq
  obtain ⟨hp,e⟩ := C.lower_eq (h hq)
  exact ⟨_,⟨hp,show C.warp (C.lower Q) ∈ D from e.symm ▸ hq⟩,e⟩
end Cap

namespace Blueprint.Good
variable (g : R.Good μ η δ) (h0 : R.Safe η 0)

def unitBlock (i : ι) := (g.tower h0).cap.pre (g.footprint h0 i)

theorem unit_cover : empty.body = ⋃ i, g.unitBlock h0 i := by
  rw [empty_body]
  ext P
  rw [mem_iUnion]
  constructor
  · intro hp
    have h : (g.tower h0).cap.warp P ∈ (g.tower h0).cap.body :=
      (g.tower h0).cap.image ▸ (show (g.tower h0).cap.warp P ∈ (g.tower h0).cap.warp '' box3
        from ⟨P,hp,rfl⟩)
    rw [(g.tower h0).cover] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,hp,hi⟩
  rintro ⟨_,hp⟩
  exact hp.1

theorem unit_bij (i : ι) :
    BijOn (g.tower h0).cap.warp (g.unitBlock h0 i) (g.footprint h0 i) :=
  (g.tower h0).cap.pre_bij ((g.tower h0).part i)

def unitEdge (e : R.edge i j) (u p : ℝ) :=
  (g.tower h0).cap.lower (g.edge h0 e u p)

theorem unit_along (e : R.edge i j) (hi : P ∈ g.unitBlock h0 i) (hj : P ∈ g.unitBlock h0 j) :
    ∃ u ∈ UnitRange, ∃ p ∈ UnitRange, P = g.unitEdge h0 e u p := by
  let C := (g.tower h0).cap
  obtain ⟨u,hu,p,hp,he⟩ := g.along h0 e ((g.unit_bij h0 i).mapsTo hi)
    ((g.unit_bij h0 j).mapsTo hj)
  have hx : g.edge h0 e u p ∈ C.body := by rw [← he]; exact (g.tower h0).part i hi.2
  obtain ⟨h1,h2⟩ := C.lower_eq hx
  exact ⟨u,hu,p,hp,C.inj hi.1 h1 (he.trans h2.symm)⟩

theorem unit_attach (e : R.edge i j) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    let X := g.unitEdge h0 e u p
    X ∈ g.unitBlock h0 i ∧ X ∈ g.unitBlock h0 j ∧
    (g.stencil h0 i).chart ((g.tower h0).cap.warp X) = (g.seam e).root.atP u p ∧
    (g.stencil h0 j).chart ((g.tower h0).cap.warp X) = (g.seam e).tip.atP u p := by
  obtain ⟨a,b,c,d⟩ := g.both h0 e hu hp
  obtain ⟨h1,h2⟩ := (g.tower h0).cap.lower_eq ((g.tower h0).part i a)
  have he : (g.tower h0).cap.warp (g.unitEdge h0 e u p) = g.edge h0 e u p := h2
  refine ⟨⟨h1,?_⟩,⟨h1,?_⟩,?_,?_⟩
  · exact (show (g.tower h0).cap.warp (g.unitEdge h0 e u p) ∈ g.footprint h0 i from he.symm ▸ a)
  · exact (show (g.tower h0).cap.warp (g.unitEdge h0 e u p) ∈ g.footprint h0 j from he.symm ▸ b)
  · rw [he,c]
  · rw [he,d]

def atlas (C : R.Complete) : g.tree.Atlas empty where
  domain := g.unitBlock h0
  closed i := (g.tower h0).cap.continuous.preimage_isClosed_of_isClosed box3_compact.isClosed
    (g.nest h0 i).closed
  cover := g.unit_cover h0
  disjoint i j h := by
    refine Set.disjoint_left.mpr (fun _ hi hj => ?_)
    exact ((g.tower h0).overlap h.1 ((g.unit_bij h0 i).mapsTo hi)
      ((g.unit_bij h0 j).mapsTo hj)).elim h.2.1 h.2.2
  chart i := (g.stencil h0 i).chart ∘ (g.tower h0).cap.warp
  continuous i := (g.stencil h0 i).chart_cont.comp
    ((g.tower h0).cap.continuous.mono inter_subset_left) (g.unit_bij h0 i).mapsTo
  bij i := (g.stencil h0 i).chart_bij.comp (g.unit_bij h0 i)
  exterior i P hp := by
    rw [empty_skin]
    exact ((g.tower h0).cap.skin_iff hp.1).trans
      (g.boundary h0 C ((g.unit_bij h0 i).mapsTo hp))
  seam _ _ e := g.seam e
  edge _ _ e := g.unitEdge h0 e
  interface _ _ e _ := g.unit_along h0 e
  attach _ _ e _ _ := g.unit_attach h0 e

include h0 in
theorem ball (C : R.Complete) :
    ∃ b : closedBall center3 (1/2) ≃ₜ g.tree.solid,
      ∃ s : sphere center3 (1/2) ≃ₜ g.tree.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point) :=
  (g.atlas h0 C).labelled_ball (g.safe h0)

#print axioms atlas
#print axioms ball
end Blueprint.Good
end SaddleShell.DividerMotion
