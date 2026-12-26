import StripTopologyBlueprint
import DividerMotionValence

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Metric SaddleShell SaddleShell.ActualFaces

structure Valid {α : Type} (S K : Set Point) (V : α → Set Point) : Prop where
  ball : ∃ b : closedBall center3 (1/2) ≃ₜ S,
    ∃ s : sphere center3 (1/2) ≃ₜ K,
    ∀ P, (s P : Point) = (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point)
  boundary : (⋃ d, V d) = K
  polygon : ∀ d, Convex ℝ (V d) ∧ PlanarFace (V d) ∧ HasTriangle (V d) ∧
    (vertices (V d)).Finite ∧ V d = convexHull ℝ (vertices (V d))
  nonflat : ∀ d e, d ≠ e → (V d ∩ V e).Nonempty → ¬PlanarFace (V d ∪ V e)
  exactFace : ∀ d e, d ≠ e → CommonFace (V d) (V e)
  sides : ∀ d, (vertices (V d)).ncard ≤ 12
  valence : ∀ P, {d | P ∈ V d}.Finite ∧ {d | P ∈ V d}.ncard ≤ 4

namespace Skin
variable {ι : Type} {μ t : ℝ} {T : Tree ι μ t}

abbrev Face (T : Tree ι μ t) := Σ i, (T.plate i).Face

def polygon (d : Face T) := d.2.polygon

theorem full (T : Tree ι μ t) : (⋃ d : Face T, polygon d) = T.skin := by
  ext P
  rw [mem_iUnion]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,_,h⟩ := d.2.mem.mp hd
    exact ⟨_,x,h⟩
  · rintro ⟨i,x,h⟩
    obtain ⟨l,hl⟩ := x.label
    exact ⟨⟨i,l⟩,l.mem.mpr ⟨x,hl,h⟩⟩

variable (G : T.Physical) (h0 : T.Safe 0) {d e : Face T}

def labels (G : T.Physical) : T.Labels (Face T) where
  name i l := ⟨i,l⟩
  adj a b := Cuts.Segment (polygon a ∩ polygon b)
  symm := by intros a b h; rw [inter_comm]; exact h
  front i j h := G.retained false h
  back i j h := G.retained true h
  free i k h := by
    rw [inter_comm]
    change Cuts.Segment (((T.plate i).base false).polygon ∩
      (Plate.Face.strip (A := T.plate i) k h).polygon)
    rw [Plate.strip_line]
    exact (T.plate _).line_segment (G.sized _) _ (level_in false)
  bridge i k h _ := by
    rw [inter_comm]
    change Cuts.Segment (((T.plate i).base true).polygon ∩
      (Plate.Face.strip (A := T.plate i) k h).polygon)
    rw [Plate.strip_line]
    exact (T.plate _).line_segment (G.sized _) _ (level_in true)

include G in
theorem sharp (d : Face T) :
    Convex ℝ (polygon d) ∧ PlanarFace (polygon d) ∧ HasTriangle (polygon d) ∧
    (vertices (polygon d)).Finite ∧ polygon d = convexHull ℝ (vertices (polygon d)) :=
  d.2.sharp (G.sized _)

include G in
theorem compact (d : Face T) : IsCompact (polygon d) := by
  obtain ⟨_,_,_,fin,eq⟩ := sharp G d
  exact eq.symm ▸ fin.isCompact_convexHull ℝ

include G h0

theorem nonflat (hne : d ≠ e) (hh : (polygon d ∩ polygon e).Nonempty) :
    ¬PlanarFace (polygon d ∪ polygon e) :=
  G.genuine h0 (fun i a => (⟨i,a⟩ : Face T)) (a := d.2) (b := e.2) hne hh

theorem proper (h : d ≠ e) :
    ProperFace (polygon d) (polygon d ∩ polygon e) := by
  refine ⟨⟨inter_subset_left,?_⟩,(sharp G d).1.inter (sharp G e).1,?_⟩
  · intro bad
    have hs : polygon d ⊆ polygon e := bad.trans inter_subset_right
    obtain ⟨P,hp,_⟩ := (sharp G d).2.2.1
    apply nonflat G h0 h ⟨P,hp,hs hp⟩
    rw [union_eq_self_of_subset_left hs]
    exact (sharp G e).2.1
  intro P hp Q hq s hs hm
  obtain ⟨a,b⟩ := G.face_chord h0 (a := d.2) (b := e.2) hp hq hs hm.2
  exact ⟨⟨hp,a⟩,⟨hq,b⟩⟩

theorem exactFace (h : d ≠ e) : CommonFace (polygon d) (polygon e) :=
  classify (sharp G d).2.1 (sharp G e).2.1 (compact G d) (compact G e)
    (nonflat G h0 h) ⟨proper G h0 h,by rw [inter_comm]; exact proper G h0 h.symm⟩

theorem valence (P : Point) :
    {d : Face T | P ∈ polygon d}.Finite ∧ {d : Face T | P ∈ polygon d}.ncard ≤ 4 := by
  have he : {d : Face T | P ∈ polygon d} = {d | (labels G).contains P d} := by
    ext d
    constructor
    · intro hp
      obtain ⟨x,hx,e⟩ := d.2.mem.mp hp
      exact ⟨_,_,x,rfl,hx,e⟩
    · rintro ⟨i,l,x,e,hx,h⟩
      subst d
      exact l.mem.mpr ⟨x,hx,h⟩
  rw [he]
  exact G.valence (labels G) h0 P

end Skin

namespace Assembly
variable (A : Assembly J) {μ η δ : ℝ} (g : A.blueprint.Good μ η δ)

theorem twelve (i : Tile J) : (g.tree.plate i).n+1 ≤ 12 :=
  (g.count i).trans_le (A.bound i)

theorem valid (h : A.blueprint.Safe η 0) :
    Valid g.tree.solid g.tree.skin (Skin.polygon (T := g.tree)) := by
  refine ⟨g.ball h A.complete,Skin.full g.tree,Skin.sharp g.physical,
    fun _ _ => Skin.nonflat g.physical (g.safe h),
    fun _ _ => Skin.exactFace g.physical (g.safe h),?_,Skin.valence g.physical (g.safe h)⟩
  rintro ⟨i,l⟩
  apply (g.degree_eq i l).trans_le
  cases l
  · exact A.twelve g i
  · exact A.twelve g i
  · exact (by decide : 4 ≤ 12)

theorem actual (h : A.blueprint.Safe η 0) (L : A.blueprint.Landing η) :
    Valid g.tree.solid g.tree.skin (A.routing.shell g L).polygon := by
  let X := A.routing.shell g L
  exact ⟨g.ball h A.complete,X.all_skin,X.faces g.physical,
    fun _ _ => X.genuine g.physical (g.safe h),
    fun _ _ => X.incidence g.physical (g.safe h),
    fun d => (X.exact_degree g d).trans_le (X.twelve (A.twelve g) d),
    X.valence g.physical (g.safe h)⟩

#print axioms valid
#print axioms actual
end Assembly

end PairedInteger.Strip.Topology
end
