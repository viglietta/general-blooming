import ShellFan

namespace SaddleShell
noncomputable section
open Set Topology

variable {ι κ α : Type*} {L : ι → Side} {K : κ → Side}

theorem on_compact_image {f g : Point → Point} (hc : ContinuousOn f box3)
    (hg : ContinuousOn (g ∘ f) box3) : ContinuousOn g (f '' box3) := by
  let : CompactSpace box3 := isCompact_iff_compactSpace.mp box3_compact
  have hm : MapsTo f box3 (f '' box3) := mapsTo_image _ _
  have hh := hc.mapsToRestrict hm
  have hu : Function.Surjective (hm.restrict f box3 (f '' box3)) := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hq := hh.isClosedMap.isQuotientMap hh hu
  rw [continuousOn_iff_continuous_domRestrict,hq.continuous_iff]
  exact hg.domRestrict

structure Rim (L : ι → Side) (α : Type*) where
  edge : α → ℝ → ℝ → Point
  cont : ∀ i, Continuous (fun Z : Point => edge i Z.1 Z.2.2)
  depth : ∀ i u p, (edge i u p).2.2 = p
  on : ∀ i u p, u ∈ UnitRange → p ∈ UnitRange → edge i u p ∈ lateral L
  full : ∀ P ∈ lateral L, ∃ i u, u ∈ UnitRange ∧ edge i u P.2.2 = P

namespace Rim

variable (A : Rim L α) (B : Rim K α) (F : Frame L) (G : Frame K)

def matching : Prop :=
  ∀ i j u v p, u ∈ UnitRange → v ∈ UnitRange → p ∈ UnitRange →
    (A.edge i u p = A.edge j v p ↔ B.edge i u p = B.edge j v p)

def sector (i : α) (Z : Point) := F.span (A.edge i Z.1 Z.2.2) Z.2.1

theorem sector_cont (i : α) : Continuous (A.sector F i) :=
  F.span_continuous.comp ((A.cont i).prodMk (continuous_fst.comp continuous_snd))

theorem sector_depth (i : α) (Z : Point) : (A.sector F i Z).2.2 = Z.2.2 :=
  A.depth _ _ _

theorem sector_mem (i : α) {Z : Point} (hz : Z ∈ box3) : A.sector F i Z ∈ cell L :=
  F.span_mem (A.on i _ _ hz.1 hz.2.2).1 hz.2.1

theorem sector_cover [Fintype ι] [Nonempty ι] {P : Point} (hp : P ∈ cell L) :
    ∃ i Z, Z ∈ box3 ∧ A.sector F i Z = P := by
  obtain ⟨Q,hq,s,hs,rfl⟩ := F.span_surjective hp
  obtain ⟨i,u,hu,he⟩ := A.full Q hq
  exact ⟨i,(u,s,Q.2.2),⟨hu,hs,hq.1.1⟩,by simp [sector,he]⟩

theorem same_sector (hm : A.matching B) {i j : α} {P Q : Point}
    (hp : P ∈ box3) (hq : Q ∈ box3) :
    A.sector F i P = A.sector F j Q ↔ B.sector G i P = B.sector G j Q := by
  unfold sector
  rw [F.span_eq (A.on _ _ _ hp.1 hp.2.2) (A.on _ _ _ hq.1 hq.2.2) hp.2.1 hq.2.1,
    G.span_eq (B.on _ _ _ hp.1 hp.2.2) (B.on _ _ _ hq.1 hq.2.2) hp.2.1 hq.2.1,
    A.depth,A.depth,B.depth,B.depth]
  by_cases he : P.2.2 = Q.2.2
  · rw [he,hm i j P.1 Q.1 Q.2.2 hp.1 hq.1 hq.2.2]
  · simp [he]

variable [Fintype ι] [Nonempty ι]

open Classical in
def chart (P : Point) : Point :=
  if h : P ∈ cell L then
    let i := (A.sector_cover F h).choose
    let Z := (A.sector_cover F h).choose_spec.choose
    B.sector G i Z
  else 0

theorem chart_sector (hm : A.matching B) (i : α) {Z : Point} (hz : Z ∈ box3) :
    A.chart B F G (A.sector F i Z) = B.sector G i Z := by
  have h := A.sector_mem F i hz
  rw [chart,dite_eq_left h]
  have hh := (A.sector_cover F h).choose_spec.choose_spec
  exact (A.same_sector B F G hm hh.1 hz).mp hh.2

theorem chart_depth (hm : A.matching B) {P : Point} (hp : P ∈ cell L) :
    (A.chart B F G P).2.2 = P.2.2 := by
  obtain ⟨i,Z,hz,rfl⟩ := A.sector_cover F hp
  rw [A.chart_sector B F G hm i hz,B.sector_depth,A.sector_depth]

theorem chart_edge (hm : A.matching B) (i : α) {u p : ℝ}
    (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    A.chart B F G (A.edge i u p) = B.edge i u p := by
  have h := A.chart_sector B F G hm i (show (u,(1:ℝ),p) ∈ box3 from
    ⟨hu,⟨zero_le_one,le_rfl⟩,hp⟩)
  simpa [sector,Frame.span_one] using h

theorem chart_cont [Finite α] (hm : A.matching B) : ContinuousOn (A.chart B F G) (cell L) := by
  let U := fun i => A.sector F i '' box3
  have h : cell L = ⋃ i, U i := by
    ext P
    rw [mem_iUnion]
    exact ⟨A.sector_cover F, by rintro ⟨i,Z,hz,rfl⟩; exact A.sector_mem F i hz⟩
  rw [h]
  apply (locallyFinite_of_finite U).continuousOn_iUnion
  · intro i
    exact (box3_compact.image (A.sector_cont F i)).isClosed
  · intro i
    apply on_compact_image (A.sector_cont F i).continuousOn
    exact (B.sector_cont G i).continuousOn.congr fun _ hz => A.chart_sector B F G hm i hz

theorem chart_injective (hm : A.matching B) : InjOn (A.chart B F G) (cell L) := by
  intro P hp Q hq he
  obtain ⟨i,Z,hz,rfl⟩ := A.sector_cover F hp
  obtain ⟨j,W,hw,rfl⟩ := A.sector_cover F hq
  rw [A.chart_sector B F G hm i hz,A.chart_sector B F G hm j hw] at he
  exact (A.same_sector B F G hm hz hw).mpr he

theorem chart_onto [Fintype κ] [Nonempty κ] (hm : A.matching B) :
    A.chart B F G '' cell L = cell K := by
  ext P
  constructor
  · rintro ⟨Q,hq,rfl⟩
    obtain ⟨j,W,hw,rfl⟩ := A.sector_cover F hq
    rw [A.chart_sector B F G hm j hw]
    exact B.sector_mem G j hw
  · intro hp
    obtain ⟨i,Z,hz,rfl⟩ := B.sector_cover G hp
    exact ⟨_,A.sector_mem F i hz,A.chart_sector B F G hm i hz⟩

end Rim
end
end SaddleShell
