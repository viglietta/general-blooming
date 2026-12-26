import DividerMotionSlabs
import ShellBoundary
import ShellReferenceModel

noncomputable section
namespace SaddleShell.DividerMotion
open Set

variable {μ t : ℝ} {A : Plate μ t} {P : Point} {D : Set Point}
namespace Plate

structure Stencil (A : Plate μ t) (D : Set Point) where
  n : ℕ
  K : Fin (n+1) → Side
  F : Frame K
  normalize : Point → Point
  cont : ContinuousOn normalize D
  bij : BijOn normalize D (cell K)
  depth : ∀ P ∈ D, (normalize P).2.2 = P.2.2
  outline : Rim K A.Edge
  corners : Corners A.K μ
  matchEdges : outline.matching (corners.rim A.F)

namespace Stencil
variable (R : A.Stencil D)

def fill := R.outline.chart (R.corners.rim A.F) R.F (A.F.fan R.corners 0)
def chart := R.fill ∘ R.normalize

theorem fill_bij : BijOn R.fill (cell R.K) (cell A.K) := by
  have h : R.fill '' cell R.K = cell A.K :=
    R.outline.chart_onto _ _ _ R.matchEdges
  rw [← h]
  exact (R.outline.chart_injective _ _ _ R.matchEdges).bijOn_image

theorem chart_bij : BijOn R.chart D (cell A.K) := R.fill_bij.comp R.bij

theorem chart_cont : ContinuousOn R.chart D :=
  (R.outline.chart_cont _ _ _ R.matchEdges).comp R.cont R.bij.mapsTo

theorem chart_depth (h : P ∈ D) : (R.chart P).2.2 = P.2.2 :=
  (R.outline.chart_depth _ _ _ R.matchEdges (R.bij.mapsTo h)).trans (R.depth P h)

theorem chart_edge (h : P ∈ D) (e : A.Edge) {u : ℝ} (hu : u ∈ UnitRange)
    (he : R.normalize P = R.outline.edge e u P.2.2) :
    R.chart P = R.corners.edge e u P.2.2 := by
  have hp : P.2.2 ∈ UnitRange := R.depth P h ▸ (R.bij.mapsTo h).1
  rw [chart,Function.comp_apply,he]
  exact R.outline.chart_edge _ _ _ R.matchEdges _ hu hp

theorem on_side (h : P ∈ D) (e : A.Edge) :
    OnSide A.K e (R.chart P).1 (R.chart P).2.1 (R.chart P).2.2 ↔
      ∃ u ∈ UnitRange, R.normalize P = R.outline.edge e u P.2.2 := by
  have hp : P.2.2 ∈ UnitRange := R.depth P h ▸ (R.bij.mapsTo h).1
  rw [R.chart_depth h]
  constructor
  · intro hs
    obtain ⟨u,hu,hx,hy⟩ :=
      (A.F.edge_exact (R.corners.l e) (R.corners.r e) (R.corners.distinct e) hp).mp hs
    refine ⟨u,hu,R.fill_bij.injOn (R.bij.mapsTo h) (R.outline.on _ _ _ hu hp).1 ?_⟩
    unfold fill
    rw [R.outline.chart_edge _ _ _ R.matchEdges _ hu hp]
    exact Prod.ext hx (Prod.ext hy (R.chart_depth h))
  · rintro ⟨u,hu,he⟩
    rw [R.chart_edge h _ hu he]
    exact R.corners.edge_on A.F e hu hp

def exposed (P : Point) := P.2.2 = 0 ∨ P.2.2 = 1 ∨
  ∃ e, 0 < (A.K e).shift ∧ ∃ u ∈ UnitRange, R.normalize P = R.outline.edge e u P.2.2

theorem outside (h : P ∈ D) : R.exposed P ↔ A.boundary (R.chart P) := by
  unfold exposed boundary
  simp only [R.on_side h]
  rw [R.chart_depth h]

def align (P X : Point) := ∃ e u, u ∈ UnitRange ∧
  R.normalize P = R.outline.edge e u P.2.2 ∧ R.corners.edge e u P.2.2 = X

theorem aligned (h : P ∈ D) {X : Point} (ha : R.align P X) : R.chart P = X := by
  obtain ⟨e,u,hu,he,hx⟩ := ha
  exact (R.chart_edge h e hu he).trans hx

end Stencil
end Plate

end SaddleShell.DividerMotion

namespace FreeNet.Distributed.DividerTree.Slabs
open SaddleShell SaddleShell.DividerMotion Set
variable {μ t : ℝ} {q : ℕ} {B : Type} [Fintype B] {m : B → Support q}
variable {T : Tree (Panel q B) μ t} {H : Plan m}

structure Boundary (H : Plan m) (T : Tree (Panel q B) μ t) where
  adjacent : ∀ i j, T.edge i j ↔ link m i j
  rim : ∀ i, (T.plate i).Stencil (H.block i)
  exterior : ∀ i P, P ∈ H.block i → (P ∈ H.toPorts.exterior ↔ (rim i).exposed P)
  seam : ∀ i j (h : T.edge i j), (T.fit i j h).Seam
  matchLeft : ∀ i j (h : T.edge i j) u p, u ∈ UnitRange → p ∈ UnitRange →
    (rim i).align (H.seam i j u p) ((seam i j h).root.atP u p)
  matchRight : ∀ i j (h : T.edge i j) u p, u ∈ UnitRange → p ∈ UnitRange →
    (rim j).align (H.seam i j u p) ((seam i j h).tip.atP u p)

namespace Boundary
variable (R : Boundary H T)

def atlas : T.Atlas H.toPorts where
  domain := H.block
  closed := H.closed
  cover := H.body
  disjoint i j h := by
    apply Set.disjoint_left.mpr
    intro P hp hq
    rcases H.overlap h.1 hp hq with he|he
    · exact h.2.1 ((R.adjacent _ _).mpr he)
    · exact h.2.2 ((R.adjacent _ _).mpr he)
  chart i := (R.rim i).chart
  continuous i := (R.rim i).chart_cont
  bij i := (R.rim i).chart_bij
  exterior i P hp := (R.exterior i P hp).trans ((R.rim i).outside hp)
  seam := R.seam
  edge i j _ := H.seam i j
  interface i j h _ := H.common ((R.adjacent i j).mp h)
  attach i j h u p hu hp :=
    let w := H.on_both ((R.adjacent i j).mp h) hu hp
    ⟨w.1,w.2,(R.rim i).aligned w.1 (R.matchLeft i j h u p hu hp),
      (R.rim j).aligned w.2 (R.matchRight i j h u p hu hp)⟩

include R in
theorem ball (h : T.Safe 0) :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ T.solid,
      ∃ s : Metric.sphere center3 (1/2) ≃ₜ T.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  R.atlas.labelled_ball h

end Boundary
#print axioms Boundary.ball
end FreeNet.Distributed.DividerTree.Slabs
