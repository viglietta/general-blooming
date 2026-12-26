import DividerMotionExterior

noncomputable section
namespace SaddleShell.DividerMotion.Blueprint.Good
open Set LeafRef
open scoped Classical
variable {ι : Type} {i j : ι} {R : Blueprint ι}
  {μ η δ u p : ℝ} {P : Point} (g : R.Good μ η δ) (h0 : R.Safe η 0)

def oriented (i : ι) : Corners (g.plate i).K μ where
  left k := (R.panel i).angle k (R.rev i)
  right k := (R.panel i).angle k (!(R.rev i))
  l k := g.vertex i k (R.rev i)
  r k := g.vertex i k (!(R.rev i))
  distinct k := ((R.panel i).angle_inj k).ne (by cases R.rev i <;> decide)

def model (i : ι) : Model ((g.nest h0 i).ref.block (some ())) μ :=
  cyclicModel (g.nest h0 i).ref () (R.panel i).count_ge _
    (g.plate i).F (g.oriented i) (R.number i) (R.previous i) (R.next i)
    _ (g.sized i) (g.plate i).E

def stencil (i : ι) : (g.plate i).Stencil (g.footprint h0 i) where
  n := (g.model h0 i).k
  K := (g.model h0 i).L
  F := (g.model h0 i).reference
  normalize := (g.nest h0 i).normal
  cont := (g.nest h0 i).normal_cont.continuousOn
  bij := by
    rw [← (g.model h0 i).domain]
    exact (g.nest h0 i).normal_bij
  depth _ _ := rfl
  outline := (g.model h0 i).outline
  corners := g.oriented i
  matchEdges := (g.model h0 i).compatible

theorem edge_eq (i : ι) (a : (R.panel i).Edge) (u p : ℝ) :
    (g.stencil h0 i).normalize (g.walk h0 i a u p) =
      (g.stencil h0 i).outline.edge a u p :=
  (g.nest h0 i).normalize_edge (R.panel i).count_ge (R.number i a) u p

theorem edge_read (i : ι) (a : (R.panel i).Edge)
    (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    (g.stencil h0 i).chart (g.walk h0 i a u p) = (g.oriented i).edge a u p := by
  have h := g.walked h0 i a hu hp
  have he : (g.walk h0 i a u p).2.2 = p := by
    unfold walk Hut.edge
    split <;> rfl
  have eq := g.edge_eq h0 i a u p
  have e := (g.stencil h0 i).chart_edge h a hu (he.symm ▸ eq)
  rw [he] at e
  exact e

theorem exposed (hi : P ∈ g.footprint h0 i) : (g.stencil h0 i).exposed P ↔
    P.2.2 = 0 ∨ P.2.2 = 1 ∨ g.visible h0 i P := by
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨a,h,u,hu,e⟩
    refine ⟨a,(g.positive _ _).mp h,u,hu,?_⟩
    exact (g.stencil h0 i).bij.injOn hi (g.walked h0 i a hu hi.2.2)
      (e.trans (g.edge_eq h0 _ _ _ _).symm)
  rintro ⟨a,h,u,hu,e⟩
  exact ⟨a,(g.positive _ _).mpr h,u,hu,
    (congrArg (g.stencil h0 i).normalize e).trans (g.edge_eq h0 _ _ _ _)⟩

theorem boundary [Fintype ι] (C : R.Complete) (hi : P ∈ g.footprint h0 i) :
    P ∈ (g.tower h0).cap.skin ↔ (g.plate i).boundary ((g.stencil h0 i).chart P) :=
  (g.outside h0 C hi).trans ((g.exposed h0 hi).symm.trans ((g.stencil h0 i).outside hi))

def param (r : Bool) (u : ℝ) := if r then 1-u else u

theorem param_mem (r : Bool) (hu : u ∈ UnitRange) : param r u ∈ UnitRange := by
  cases r
  · exact hu
  exact ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩

theorem param_param (r : Bool) (u : ℝ) : param r (param r u) = u := by cases r <;> simp [param]

def edge (e : R.edge i j) (u p : ℝ) : Point :=
  g.walk h0 i (R.pair i j e).i (param (R.rev i) u) p

theorem along (e : R.edge i j) (hi : P ∈ g.footprint h0 i) (hj : P ∈ g.footprint h0 j) :
    ∃ u ∈ UnitRange, ∃ p ∈ UnitRange, P = g.edge h0 e u p := by
  obtain ⟨u,hu,he⟩ := g.walk_joint h0 e hi hj
  exact ⟨_,param_mem (R.rev i) hu,P.2.2,hi.2.2,by rw [edge,param_param];exact he⟩

def tip (i : ι) (a : (R.panel i).Edge) (p : ℝ) (b : Bool) : ℝ × ℝ :=
  ((g.vertex i a b).X p,(g.vertex i a b).Y p)
def join (f : Bool → ℝ × ℝ) (a b : Bool) (u p : ℝ) : Point :=
  ((1-u)*(f a).1+u*(f b).1,(1-u)*(f a).2+u*(f b).2,p)
theorem reverse_join (f : Bool → ℝ × ℝ) (a b : Bool) (u p : ℝ) :
    join f b a (1-u) p = join f a b u p := by simp [join,add_comm]

theorem from_left (e : R.edge i j) (u p : ℝ) :
    (g.oriented i).edge (R.pair i j e).i (param (R.rev i) u) p =
      (g.seam e).root.atP u p := by
  let f := g.tip i (R.pair i j e).i p
  change join f (R.rev i) (!(R.rev i)) (param (R.rev i) u) p = join f false true u p
  cases R.rev i
  · rfl
  exact reverse_join _ _ _ _ _

theorem bool_rev (f : Equiv.Perm Bool) (b : Bool) : (!(f b)) = f (!b) := by
  have h : f b ≠ f (!b) := f.injective.ne (by cases b <;> decide)
  cases a : f b <;> cases c : f (!b) <;> simp_all

theorem from_right (e : R.edge i j) (u p : ℝ) :
    (g.oriented j).edge (R.pair i j e).j (1-param (R.rev i) u) p =
      (g.seam e).tip.atP u p := by
  let f := g.tip j (R.pair i j e).j p
  let d := (R.pair i j e).ends
  change join f (R.rev j) (!(R.rev j)) (1-param (R.rev i) u) p = join f (d false) (d true) u p
  rw [R.child_rev e,bool_rev]
  cases R.rev i
  · exact reverse_join f (d false) (d true) u p
  simp only [param,ite_true,sub_sub_cancel]
  rfl

theorem both (e : R.edge i j) (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    let X := g.edge h0 e u p
    X ∈ g.footprint h0 i ∧ X ∈ g.footprint h0 j ∧
    (g.stencil h0 i).chart X = (g.seam e).root.atP u p ∧
    (g.stencil h0 j).chart X = (g.seam e).tip.atP u p := by
  have h := param_mem (R.rev i) hu
  have k : 1-param (R.rev i) u ∈ UnitRange := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have a := g.walk_pair h0 e h p
  refine ⟨g.walked h0 _ _ h hp,?_,(g.edge_read h0 _ _ h hp).trans (g.from_left e u p),?_⟩
  · rw [edge,a]
    exact g.walked h0 _ _ k hp
  rw [edge,a]
  exact (g.edge_read h0 _ _ k hp).trans (g.from_right e u p)

#print axioms boundary
#print axioms both
end SaddleShell.DividerMotion.Blueprint.Good
