import StripTopologyRim
import StripSocketWeld

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open SaddleShell
open SaddleMount.EffectivePlane (Plane lift residual offset rear)
open SaddleMount.Strip (world chart_x chart_y U W side side_boundary side_inside value Weld)
open SaddleMount.ExplicitNormal (dot dot_comm)

namespace Seam

variable {A B : Original} {a b c d : Plane} {J' : Joint} {τ σ s z : ℝ} {e : A.Edge}

def Rim (A : Original) (e : A.Edge) (a c : Plane) (τ s : ℝ) :=
  ∀ x y r, (A.side e).slack x y 0 + r*s = 0 ↔
    residual c (world a (x,y,r*τ)) = 0

structure Supports (A : Original) (e : A.Edge) (a c : Plane) : Prop where
  first : residual c (world a (flat (endpoint A e false))) = 0
  last : residual c (world a (flat (endpoint A e true))) = 0
  inside : ∀ v : A.polygon.Vertex, residual c (world a (flat v.val)) ≤ 0

theorem supports_exact (h : Supports A e a c) (t : ℝ)
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (neq : c.1 ≠ a.1)
    (pos : 0 < SaddleMount.Strip.radius a c) : Exact A e (side t ha hc neq pos) := by
  have u (p : SaddlePolygon.Point) : placed t (flat p) = flat p := by simp [placed,flat]
  constructor
  · apply (side_boundary t (flat (endpoint A e false)) ha hc neq pos).mpr
    rw [u]
    exact h.first
  · apply (side_boundary t (flat (endpoint A e true)) ha hc neq pos).mpr
    rw [u]
    exact h.last
  intro v
  apply (side_inside t (flat v.val) ha hc neq pos).mpr
  rw [u]
  exact h.inside v

theorem supports_rim (h : Supports A e a c) (t : ℝ)
    (ha : dot a.1 a.1 = 1) (hc : dot c.1 c.1 = 1) (neq : c.1 ≠ a.1)
    (pos : 0 < SaddleMount.Strip.radius a c) : Rim A e a c t (SaddleMount.Strip.shift a c t) := by
  let L := side t ha hc neq pos
  have p := supports_exact h t ha hc neq pos
  intro x y r
  rw [p.unique,show L.slack x y 0+r*SaddleMount.Strip.shift a c t=L.slack x y r by
    change L.slack x y 0 + r*L.shift = _
    unfold SaddleShell.Side.slack
    ring]
  exact side_boundary t (x,y,r) ha hc neq pos

theorem seam_from_planes (F : A.Pair B J') (u : Bool)
    (ha : A.frame.f = world a) (hb : B.frame.f = world b)
    (w : Weld a b c d) (t : ℚ)
    (l : Rim A (F.near u) a c t s)
    (r : Rim B (F.far u) b d t z) :
    let D := inset J'.start t t
    ∃ x, OnRear A F.i u t D s x ∧ OnRear B F.j (F.ends u) t D z x := by
  intro D
  let v := rear a b c (-t)
  obtain ⟨aa,bb,cc⟩ := SaddleMount.EffectivePlane.incidence
    (a:=offset a (-t)) (b:=offset b (-t)) (c:=c) w.first
  have dd := (SaddleMount.EffectivePlane.incidence
    (a:=offset a (-t)) (b:=offset b (-t)) (c:=d) w.second).2.2
  change dot (rear a b d (-t)) d.1 = d.2 at dd
  rw [w.seam] at dd
  have av : (value v a:ℝ) = -(t:ℝ) := by
    change dot v a.1 = a.2 + -t at aa
    rw [value,aa]
    push_cast
    ring
  have bv : (value v b:ℝ) = -(t:ℝ) := by
    change dot v b.1 = b.2 + -t at bb
    rw [value,bb]
    push_cast
    ring
  have cv : residual c (lift v) = 0 := by
    rw [residual_point,value,show dot v c.1 = c.2 from cc,sub_self,Rat.cast_zero]
  have dv : residual d (lift v) = 0 := by
    rw [residual_point,value,show dot v d.1 = d.2 from dd,sub_self,Rat.cast_zero]
  let p := ((SaddleMount.Strip.chart a v).1,(SaddleMount.Strip.chart a v).2.1)
  let q := ((SaddleMount.Strip.chart b v).1,(SaddleMount.Strip.chart b v).2.1)
  let P : SaddlePolygon.Point := (p.1,p.2)
  let Q : SaddlePolygon.Point := (q.1,q.2)
  have x : world a (place P t) = lift v := world_point w.parent v av
  have y : world b (place Q t) = lift v := world_point w.child v bv
  have x' := (congrFun ha (place P t)).trans x
  have y' := (congrFun hb (place Q t)).trans y
  obtain ⟨o,k⟩ := joint_depth F (x'.trans y'.symm)
  refine ⟨lift v,⟨P,x',o,?_⟩,⟨Q,y',k,?_⟩⟩
  · have j := l P.1 P.2 1
    rw [one_mul,one_mul] at j
    exact eq_neg_of_add_eq_zero_left (j.mpr ((congrArg (residual c) x).trans cv))
  have j := r Q.1 Q.2 1
  rw [one_mul,one_mul] at j
  exact eq_neg_of_add_eq_zero_left (j.mpr ((congrArg (residual d) y).trans dv))

variable {ι : Type}

structure Field (R : Blueprint ι) (ω : ℝ) (t : ℚ) where
  base : ι → Plane
  frame : ∀ i, (R.panel i).frame.f = world (base i)
  plane : ∀ i, (R.panel i).Edge → Plane
  shift : ∀ i, (R.panel i).Edge → ℝ
  range : ∀ i e, R.hinge i e = none → ω/2 < shift i e ∧ shift i e < 3*ω/2
  fresh : ∀ i e, R.hinge i e = none →
    (∀ j, ∀ h : R.edge j i, ∀ b, (R.pair j i h).far b ≠ e) → shift i e = ω
  rim : ∀ i e, R.hinge i e = none → Rim (R.panel i) e (base i) (plane i e) t (shift i e)
  weld : ∀ i j, ∀ h : R.edge i j, ∀ b,
    Weld (base i) (base j) (plane i ((R.pair i j h).near b)) (plane j ((R.pair i j h).far b))

def Field.welded {R : Blueprint ι} {ω : ℝ} {t : ℚ} (F : Field R ω t) : Welded R ω t where
  shift := F.shift
  bounds := F.range
  starts := F.fresh
  seam i j h b := seam_from_planes (R.pair i j h) b (F.frame i) (F.frame j)
    (F.weld i j h b) t (F.rim i _ (R.pFree i j h b)) (F.rim j _ (R.cFree i j h b))

#print axioms supports_rim
#print axioms Field.welded
end Seam
end PairedInteger.Strip.Topology
end
