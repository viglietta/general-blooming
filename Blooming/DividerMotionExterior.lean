import DividerMotionNest

noncomputable section
namespace SaddleShell.DividerMotion.Blueprint
open Set
open scoped Classical
variable {ι : Type} {i j : ι} {R : Blueprint ι}
  {μ η δ u p v : ℝ} {P : Point}

theorem Complete.adjacent (C : R.Complete) (i : ι) (e : (R.panel i).Edge)
    (h : R.hinge i e ≠ none) (b : Bool) :
    R.hinge i ((R.panel i).angle e b) = none := by
  rcases C i e h with ⟨j,g,rfl⟩|⟨j,g,rfl⟩
  · exact R.pFree i j g b
  · obtain ⟨a,rfl⟩ := (R.pair j i g).ends.surjective b
    exact R.cFree j i g a

theorem base_free (R : Blueprint ι) (i : ι) :
    R.hinge i (R.base i) = none ↔ i = R.hub := by
  constructor
  · intro h
    by_contra hi
    obtain ⟨j,e⟩ := R.parent i hi
    rw [R.incoming e,R.cHinge] at h
    contradiction
  rintro rfl
  rw [R.base_root]
  exact R.bridge

namespace Good
variable (g : R.Good μ η δ) (h0 : R.Safe η 0)
  {e f : (R.panel i).Edge}

theorem walk_eq (hu : u ∈ UnitRange) (hv : v ∈ UnitRange) (p : ℝ) :
    g.walk h0 i e u p = g.walk h0 i f v p ↔
    LeafRef.Cyclic (R.number i e) (R.number i f) u v := by
  let A := g.nest h0 i
  have hinj : Function.Injective A.normal := by
    rintro ⟨x,y,z⟩ ⟨w,a,b⟩ h
    simp only [Hut.normal,Prod.mk.injEq] at h
    obtain ⟨rfl,h,rfl⟩ := h
    exact Prod.ext rfl (Prod.ext (by linarith) rfl)
  rw [← hinj.eq_iff,walk,walk]
  rw [A.normalize_edge (R.panel i).count_ge,A.normalize_edge (R.panel i).count_ge]
  exact LeafRef.outline_eq _ _ _ _ _ hu hv

def visible (i : ι) (P : Point) :=
  ∃ e, R.hinge i e = none ∧ ∃ u ∈ UnitRange, P = g.walk h0 i e u P.2.2

theorem visible_end (C : R.Complete) (i : ι) (e : (R.panel i).Edge)
    (h : R.hinge i e ≠ none) (hu : u = 0 ∨ u = 1)
    (a : P = g.walk h0 i e u P.2.2) : g.visible h0 i P := by
  have h1 : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  have hz : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  rcases hu with rfl|rfl
  · refine ⟨_,C.adjacent i e (h := h) (R.rev i),1,h1,a.trans ?_⟩
    exact (g.walk_eq h0 hz h1 _).mpr
      (.inr (.inr ⟨by rw [R.previous,sub_add_cancel],rfl,rfl⟩))
  refine ⟨_,C.adjacent i e (h := h) (!(R.rev i)),0,hz,a.trans ?_⟩
  exact (g.walk_eq h0 h1 hz _).mpr (.inr (.inl ⟨R.next _ _,rfl,rfl⟩))

theorem visible_top (C : R.Complete) (hi : P ∈ g.footprint h0 i)
    (h : P.2.1 = (g.nest h0 i).top P.1)
    (hh : ∀ j, R.edge i j → P.1 ∉ (g.nest h0 j).interior) : g.visible h0 i P := by
  obtain ⟨a,ha,u,hu,he⟩ := g.walk_ceil h0 hi h
  by_cases hf : R.hinge i a = none
  · exact ⟨a,hf,u,hu,he⟩
  rcases C i a hf with ⟨j,b,rfl⟩|⟨j,b,rfl⟩
  · have hb := hh j b
    have hx := congrArg Prod.fst he
    rw [hx,g.inside_child h0 b] at hb
    exact g.visible_end h0 C _ _ hf (by rcases hu with ⟨c,d⟩; grind) he
  exact (ha (R.incoming b).symm).elim

theorem visible_clear (hi : P ∈ g.footprint h0 i)
    (h : P.2.1 = (g.nest h0 i).top P.1) (hv : g.visible h0 i P)
    (j : ι) (b : R.edge i j) : P.1 ∉ (g.nest h0 j).interior := by
  intro bad
  have base : (g.nest h0 j).base = (g.nest h0 i).top := (g.tower h0).rise i j b
  have hj : P ∈ g.footprint h0 j := by
    refine ⟨Ioo_subset_Icc_self bad,⟨?_,?_⟩,hi.2.2⟩
    · rw [base,h]
    · rw [h,← base]; exact (g.nest h0 j).below _
  obtain ⟨u,hu,e⟩ := g.walk_joint h0 b hi hj
  have hx := congrArg Prod.fst e
  rw [hx,g.inside_child h0 b] at bad
  obtain ⟨a,ha,v,hv,eq⟩ := hv
  rcases (g.walk_eq h0 hu hv _).mp (e.symm.trans eq) with h|h|h
  · have he := (R.number i).injective h.1
    rw [← he,R.pHinge] at ha
    contradiction
  · exact bad.2.ne h.2.1
  exact bad.1.ne' h.2.1

theorem outside [Fintype ι] (C : R.Complete) (hi : P ∈ g.footprint h0 i) :
    P ∈ (g.tower h0).cap.skin ↔ P.2.2 = 0 ∨ P.2.2 = 1 ∨ g.visible h0 i P := by
  rw [(g.tower h0).exposed (i := i) hi]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro (⟨h,rfl⟩|⟨h,k⟩)
    · obtain ⟨u,hu,he⟩ := g.walk_floor h0 hi h
      exact ⟨_,(R.base_free _).mpr rfl,u,hu,he⟩
    exact g.visible_top h0 C hi h k
  intro hv
  obtain ⟨a,ha,u,hu,he⟩ := hv
  by_cases e : a = R.base i
  · subst a
    rw [g.walk_zero,Hut.edge,ite_eq_left rfl] at he
    exact .inl ⟨(congrArg (fun P : Point => P.2.1) he).trans
      (congrArg (g.nest h0 i).base (congrArg Prod.fst he).symm),(R.base_free i).mp ha⟩
  have h : P.2.1 = (g.nest h0 i).top P.1 := by
    rw [walk,Hut.edge,ite_eq_right ((R.is_zero i a).not.mpr e)] at he
    exact (congrArg (fun P : Point => P.2.1) he).trans
      (congrArg (g.nest h0 i).top (congrArg Prod.fst he).symm)
  exact .inr ⟨h,g.visible_clear h0 hi h ⟨a,ha,u,hu,he⟩⟩

#print axioms outside
end Good
end SaddleShell.DividerMotion.Blueprint
