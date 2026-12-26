import DividerMotionMiter
import ShellBall

noncomputable section
namespace SaddleShell.DividerMotion
open Set Metric

variable {μ t : ℝ} {A : Plate μ t} {P Q : Point}
namespace Plate

def physical (A : Plate μ t) (P : Point) := A.E.f (placed t P)
def boundary (A : Plate μ t) (P : Point) :=
  P.2.2 = 0 ∨ P.2.2 = 1 ∨ ∃ i, 0 < (A.K i).shift ∧ OnSide A.K i P.1 P.2.1 P.2.2

theorem mark_boundary (p : A.Mark) : A.boundary p.pos := by
  obtain ⟨l,h⟩ := p.label
  cases l with
  | front => exact .inl h.2
  | back => exact .inr (.inl h.2)
  | strip k hk => exact .inr (.inr ⟨k,hk,h.1⟩)

theorem boundary_mark (h : P ∈ cell A.K) (hb : A.boundary P) :
    ∃ p : A.Mark, p.pos = P := by
  rcases hb with h0|h1|⟨k,hk,hs⟩
  · exact ⟨⟨P,none,.inl ⟨h,.inl h0⟩⟩,rfl⟩
  · exact ⟨⟨P,none,.inl ⟨h,.inr h1⟩⟩,rfl⟩
  by_cases e : A.fixed = some k
  · exact ⟨⟨P,none,.inr ⟨k,e,hs⟩⟩,rfl⟩
  exact ⟨⟨P,some k,hs,hk,e⟩,rfl⟩

theorem physical_tube (hp : P ∈ cell A.K) :
    ∃ X ∈ A.front, sqDist (A.physical P) X ≤ (20*radius μ)^2 := by
  obtain ⟨x,y,hx,hb⟩ := A.F.cell_tube (x := P.1) (y := P.2.1) (p := P.2.2)
    hp A.thick A.small
  refine ⟨_,⟨x,y,hx,rfl⟩,(A.E.rigid _ _).le.trans ?_⟩
  change sqDist (P.1,P.2.1,P.2.2*t) (x,y,0) ≤ _
  linarith [sq_nonneg (radius μ)]

end Plate

namespace Tree
variable {ι β : Type*} (T : Tree ι μ t) {i j : ι}

def solid := ⋃ i, (T.plate i).physical '' cell (T.plate i).K
def skin := {R : Point | ∃ i, ∃ p : (T.plate i).Mark, p.openAt 1 = R}

theorem cells_far (h : T.Safe 0) (hne : T.remote i j) (hp : P ∈ cell (T.plate i).K)
    (hq : Q ∈ cell (T.plate j).K) :
    (T.plate i).physical P ≠ (T.plate j).physical Q := by
  obtain ⟨X,hX,hp⟩ := Plate.physical_tube hp
  obtain ⟨Y,hY,hq⟩ := Plate.physical_tube hq
  have hd := h.clear _ _ hne X hX Y hY
  simp only [frontAt,run_zero] at hd
  exact leaf_tubes (T.plate i).F.small T.far hd hp hq

variable [Fintype β]

structure Atlas (H : Ports β) where
  domain : ι → Set Point
  closed : ∀ i, IsClosed (domain i)
  cover : H.body = ⋃ i, domain i
  disjoint : ∀ i j, T.remote i j → Disjoint (domain i) (domain j)
  chart : ι → Point → Point
  continuous : ∀ i, ContinuousOn (chart i) (domain i)
  bij : ∀ i, BijOn (chart i) (domain i) (cell (T.plate i).K)
  exterior : ∀ i P, P ∈ domain i → (P ∈ H.exterior ↔ (T.plate i).boundary (chart i P))
  seam : ∀ i j (h : T.edge i j), (T.fit i j h).Seam
  edge : ∀ i j, T.edge i j → ℝ → ℝ → Point
  interface : ∀ i j (h : T.edge i j) P, P ∈ domain i → P ∈ domain j →
    ∃ u ∈ UnitRange, ∃ p ∈ UnitRange, P = edge i j h u p
  attach : ∀ i j (h : T.edge i j) u p, u ∈ UnitRange → p ∈ UnitRange →
    let X := edge i j h u p
    X ∈ domain i ∧ X ∈ domain j ∧
      chart i X = (seam i j h).root.atP u p ∧ chart j X = (seam i j h).tip.atP u p

namespace Atlas
variable {T} {H : Ports β} (R : T.Atlas H)

def piece (i : ι) := (T.plate i).physical ∘ R.chart i

theorem continuous_piece (i : ι) : ContinuousOn (R.piece i) (R.domain i) :=
  ((T.plate i).E.cont.comp (show Continuous (placed t) by unfold placed; fun_prop)).comp_continuousOn
    (R.continuous i)

theorem adjacent (h : T.edge i j) (hp : P ∈ R.domain i) (hq : Q ∈ R.domain j) :
    R.piece i P = R.piece j Q ↔ P = Q := by
  have eq := (R.seam i j h).exact_contact ((R.bij i).mapsTo hp) ((R.bij j).mapsTo hq)
  refine eq.trans ⟨?_,?_⟩
  · rintro ⟨u,hu,p,hp',a,b⟩
    obtain ⟨hi,hj,ha,hb⟩ := R.attach _ _ h u p hu hp'
    exact ((R.bij i).injOn hp hi (a.trans ha.symm)).trans
      ((R.bij j).injOn hj hq (hb.trans b.symm))
  · rintro rfl
    obtain ⟨u,hu,p,hp',e⟩ := R.interface _ _ h P hp hq
    rw [e]
    exact ⟨u,hu,p,hp',(R.attach _ _ h u p hu hp').2.2⟩

theorem identifies (h : T.Safe 0) (hp : P ∈ R.domain i) (hq : Q ∈ R.domain j) :
    R.piece i P = R.piece j Q ↔ P = Q := by
  by_cases e : i = j
  · subst j
    exact ⟨fun he => (R.bij i).injOn hp hq
      (Panel.same_place (T.plate i).thick ((T.plate i).E.injective he)),
      fun he => congrArg _ he⟩
  by_cases hi : T.edge i j
  · exact R.adjacent hi hp hq
  by_cases hj : T.edge j i
  · exact eq_comm.trans ((R.adjacent hj hq hp).trans eq_comm)
  have hr : T.remote i j := ⟨e,hi,hj⟩
  exact iff_of_false (T.cells_far h hr ((R.bij i).mapsTo hp) ((R.bij j).mapsTo hq))
    (fun he => Set.disjoint_left.mp (R.disjoint _ _ hr) hp (he.symm ▸ hq))

theorem has_block (hp : P ∈ H.body) : ∃ i, P ∈ R.domain i :=
  mem_iUnion.mp (R.cover ▸ hp : P ∈ ⋃ i, R.domain i)

open Classical in
def glue (P : Point) : Point :=
  if h : P ∈ H.body then R.piece (R.has_block h).choose P else 0

theorem glue_eq (h : T.Safe 0) (hp : P ∈ R.domain i) : R.glue P = R.piece i P := by
  have hb : P ∈ H.body := by rw [R.cover]; exact mem_iUnion.mpr ⟨i,hp⟩
  rw [glue,dite_eq_left hb]
  exact (R.identifies h (R.has_block hb).choose_spec hp).mpr rfl

theorem on_body [Finite ι] (h : T.Safe 0) : ContinuousOn R.glue H.body := by
  rw [R.cover]
  apply (locallyFinite_of_finite R.domain).continuousOn_iUnion R.closed
  exact fun i => (R.continuous_piece i).congr fun _ hp => R.glue_eq h hp

theorem injective (h : T.Safe 0) : InjOn R.glue H.body := by
  intro P hp Q hq he
  obtain ⟨i,hi⟩ := R.has_block hp
  obtain ⟨j,hj⟩ := R.has_block hq
  rw [R.glue_eq h hi,R.glue_eq h hj] at he
  exact (R.identifies h hi hj).mp he

theorem body_image (h : T.Safe 0) : R.glue '' H.body = T.solid := by
  ext X
  rw [solid,mem_iUnion]
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨i,hi⟩ := R.has_block hP
    exact ⟨i,_,(R.bij i).mapsTo hi,(R.glue_eq h hi).symm⟩
  · rintro ⟨i,P,hP,rfl⟩
    obtain ⟨Q,hQ,rfl⟩ := (R.bij i).surjOn hP
    exact ⟨Q,by rw [R.cover]; exact mem_iUnion.mpr ⟨i,hQ⟩,R.glue_eq h hQ⟩

theorem skin_image (h : T.Safe 0) : R.glue '' H.exterior = T.skin := by
  ext X
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨i,hi⟩ := R.has_block hP.1
    obtain ⟨p,hp⟩ := Plate.boundary_mark ((R.bij i).mapsTo hi) ((R.exterior _ _ hi).mp hP)
    exact ⟨i,p,p.start.trans ((congrArg (T.plate i).physical hp).trans (R.glue_eq h hi).symm)⟩
  · rintro ⟨i,p,rfl⟩
    obtain ⟨Q,hQ,hq⟩ := (R.bij i).surjOn p.mem
    refine ⟨Q,(R.exterior _ _ hQ).mpr (hq.symm ▸ Plate.mark_boundary p),?_⟩
    rw [R.glue_eq h hQ,p.start,piece,Function.comp_apply,hq]
    rfl

include R in
theorem labelled_ball [Finite ι] (h : T.Safe 0) :
    ∃ b : closedBall center3 (1/2) ≃ₜ T.solid,
      ∃ s : sphere center3 (1/2) ≃ₜ T.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point) := by
  let g := R.glue ∘ H.warp
  have hc : ContinuousOn g box3 := (R.on_body h).comp H.warp_continuous.continuousOn
    (fun P hP => by rw [← H.warp_box];exact ⟨P,hP,rfl⟩)
  have hi : InjOn g box3 := by
    intro P hp Q hq he
    apply H.warp_injective
    apply R.injective h _ _ he <;> rw [← H.warp_box]
    · exact ⟨P,hp,rfl⟩
    · exact ⟨Q,hq,rfl⟩
  have hb : g '' box3 = T.solid := by rw [image_comp,H.warp_box,R.body_image h]
  have hs : g '' boxSurface = T.skin := by rw [image_comp,H.warp_surface,R.skin_image h]
  exact ⟨(Homeomorph.setCongr box_ball.symm).trans (embedCompact box3_compact hc hi hb),
    (Homeomorph.setCongr box_sphere.symm).trans (embedCompact boxSurface_compact
      (hc.mono (fun _ h => h.1)) (hi.mono (fun _ h => h.1)) hs),fun _ => rfl⟩
end Atlas
end Tree
#print axioms Tree.Atlas.labelled_ball
end SaddleShell.DividerMotion
