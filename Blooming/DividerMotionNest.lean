import DividerMotionNumber

noncomputable section
namespace SaddleShell.DividerMotion
open Set
open scoped Classical
variable {ι : Type} {i j k : ι} {R : Blueprint ι}
  {μ η δ u p x : ℝ} {P : Point}

namespace Blueprint
def Complete (R : Blueprint ι) : Prop :=
  ∀ i, ∀ e : (R.panel i).Edge, R.hinge i e ≠ none →
    (∃ j, ∃ a : R.edge i j, e = (R.pair i j a).i) ∨
    (∃ j, ∃ a : R.edge j i, e = (R.pair j i a).j)

namespace Good
variable (g : R.Good μ η δ) (h0 : R.Safe η 0)
include g in
theorem positive_eta : 0 < η := by linarith [g.small.1,g.far]

def nest (i : ι) : Hut :=
  if h : i = R.hub then Hut.first else
    (nest (R.up i h)).child (R.inner g.positive_eta h0 (R.uplink i h))
termination_by R.rank i
decreasing_by rw [R.rank_edge (R.uplink i h)]; omega

theorem nest_hub : g.nest h0 R.hub = Hut.first := by rw [nest,dite_eq_left rfl]

theorem nest_child (h : R.edge i j) :
    g.nest h0 j = (g.nest h0 i).child (R.inner g.positive_eta h0 h) := by
  have a := R.no_hub h
  rw [nest,dite_eq_right a]
  have e := R.unique _ _ _ h (R.uplink j a)
  subst i
  rfl

def tower : Tower R where
  span := g.nest h0
  hub := g.nest_hub h0
  rise i j e := by rw [g.nest_child h0 e]; rfl
  nested i j e := by rw [g.nest_child h0 e]; exact Hut.nested _ _
  siblings i j k e f x a b := by
    rw [g.nest_child h0 e] at a
    rw [g.nest_child h0 f] at b
    let m := R.number i (R.pair i j e).i
    let n := R.number i (R.pair i k f).i
    rcases lt_trichotomy m.val n.val with h|h|h
    · exact (R.separated e f ((g.nest h0 i).separates _ _ a b h)).elim
    · have eq := (R.number i).injective (show m = n from Fin.ext h)
      have u := R.pHinge i j e
      rw [eq,R.pHinge] at u
      exact (Option.some.inj u).symm
    exact (R.separated f e ((g.nest h0 i).separates _ _ b a h)).elim

abbrev footprint (i : ι) := (g.nest h0 i).block
def walk (i : ι) (e : (R.panel i).Edge) (u p : ℝ) :=
  (g.nest h0 i).edge (R.number i e) u p

theorem walked (i : ι) (e : (R.panel i).Edge) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    g.walk h0 i e u p ∈ g.footprint h0 i :=
  (g.nest h0 i).in_block (R.panel i).count_ge _ hu hp

theorem walk_zero (i : ι) (u p : ℝ) :
    g.walk h0 i (R.base i) u p =
      (g.nest h0 i).edge (0 : (R.panel i).Edge) u p := by rw [walk,R.initial]

theorem walk_pair (e : R.edge i j) (hu : u ∈ UnitRange) (p : ℝ) :
    g.walk h0 i (R.pair i j e).i u p = g.walk h0 j (R.pair i j e).j (1-u) p := by
  rw [← R.incoming e,g.walk_zero,g.nest_child h0 e]
  exact (g.nest h0 i).reverses _ (R.inner g.positive_eta h0 e) hu p

theorem walk_floor (hi : P ∈ g.footprint h0 i)
    (h : P.2.1 = (g.nest h0 i).base P.1) :
    ∃ u ∈ UnitRange, P = g.walk h0 i (R.base i) u P.2.2 := by
  obtain ⟨u,hu,he⟩ := (g.nest h0 i).bottom (l := (R.panel i).polygon.n (R.panel i).start) hi h
  exact ⟨u,hu,he.trans (g.walk_zero _ _ _ _).symm⟩

theorem walk_joint (e : R.edge i j)
    (hi : P ∈ g.footprint h0 i) (hj : P ∈ g.footprint h0 j) :
    ∃ u ∈ UnitRange, P = g.walk h0 i (R.pair i j e).i u P.2.2 := by
  have hb : (g.nest h0 j).base = (g.nest h0 i).top := (g.tower h0).rise i j e
  obtain ⟨v,hv,h⟩ := g.walk_floor h0 hj
    (le_antisymm (by rw [hb]; exact hi.2.1.2) hj.2.1.1)
  have hu : 1-v ∈ UnitRange := ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  exact ⟨1-v,hu,by rw [g.walk_pair h0 e hu,sub_sub_cancel,← R.incoming e]; exact h⟩

theorem inside_child (e : R.edge i j) (u : ℝ) (p : ℝ) :
    (g.walk h0 i (R.pair i j e).i u p).1 ∈ (g.nest h0 j).interior ↔ 0 < u ∧ u < 1 := by
  have h := R.inner g.positive_eta h0 e
  rw [walk,Hut.edge,ite_eq_right h.ne,g.nest_child h0 e]
  exact (g.nest h0 i).over h u

theorem walk_ceil (hi : P ∈ g.footprint h0 i)
    (h : P.2.1 = (g.nest h0 i).top P.1) :
    ∃ e : (R.panel i).Edge, e ≠ R.base i ∧ ∃ u ∈ UnitRange,
      P = g.walk h0 i e u P.2.2 := by
  let A := g.nest h0 i
  obtain ⟨v,hv,hx⟩ := LeafRef.topX_onto A.ref () (R.panel i).count_ge hi.1
  obtain ⟨k,hk,u,hu,eq⟩ := LeafRef.run_surj (by linarith [(R.panel i).count_ge]) hv
  let e := (R.number i).symm k
  have a : R.number i e = k := (R.number i).apply_symm_apply _
  refine ⟨e,fun z => hk (a.symm.trans ((R.is_zero _ _).mpr z)),u,hu,?_⟩
  rw [walk,a,Hut.edge,ite_eq_right hk]
  have b : A.atX k u = P.1 := by rw [Hut.atX,eq,hx]
  exact Prod.ext b.symm (Prod.ext (h.trans (congrArg A.top b.symm)) rfl)

end Good
end Blueprint
#print axioms Blueprint.Good.tower
#print axioms Blueprint.Good.walk_joint
end SaddleShell.DividerMotion
