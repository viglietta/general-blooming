import SolverBookDevelopmentCourse
import SolverFanJointCongruent

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Spine (aligned opening normPair cosine norm_pos radial edge side turn)
variable {f g : Face} {z : Spin}

private theorem solve {A B S N c d : ℝ}
    (eq : A^2+B^2*S=N^2) (n : 0 < N) (s : 0 < S)
    (ok : d^2+S*c^2=2*c) (t : (1-S*c)*B + d*A=0)
    (u : (1-S*c)*A - d*S*B ≤ 0) :
    d=B/N ∧ c=(1+A/N)/S := by
  let v := (1-S*c)*A - d*S*B
  have e : v^2=N^2 := by
    unfold v
    linear_combination eq + S*(A^2+B^2*S)*ok - S*((1-S*c)*B+d*A)*t
  have a : v = -N := by
    have r : (v+N)*(v-N) = 0 := by linear_combination e
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp r).resolve_right (sub_neg.mpr (lt_of_le_of_lt u n)).ne)
  have h : v+N=0 := by rw [a,neg_add_cancel]
  unfold v at h
  constructor
  · rw [eq_div_iff n.ne']
    apply mul_right_cancel₀ n.ne'
    linear_combination A*t-B*h-d*eq
  rw [eq_div_iff s.ne',add_comm (1:ℝ),← sub_eq_iff_eq_add,eq_div_iff n.ne']
  apply mul_right_cancel₀ n.ne'
  linear_combination -A*h-S*B*t+(1-S*c)*eq

def relative (f : Face) (g : Face) (z : Spin) (a : FreeNet.Spin.valid (axis f) z) :=
  transport (rotation (axis f) (origin f) z a) g

theorem Joint.radial (h : Joint f g) (a : FreeNet.Spin.valid (axis f) z) :
    Spine.radial (relative f g z a) =
      action (edge f) (Spine.radial g) z.1 z.2 := by
  have b : coords (turnAt (axis f) z (origin f) (point g.hi)) = f.hi := by
    rw [h.hi]
    ext <;> simp [turnAt,origin,SaddleKin.add,SaddleKin.sub,SaddleKin.transform,
      SaddleKin.sm,SaddleKin.cross,point,coords]
  change coords (turnAt (axis f) z (origin f) (point g.apex)) -
      coords (turnAt (axis f) z (origin f) (point g.hi)) = _
  rw [b,Spine.radial,h.hi]
  change f.hi + action (edge f) (g.apex-f.hi) z.1 z.2 - f.hi = _
  exact add_sub_cancel_left _ _

theorem Joint.unique (h : Joint f g) (a : FreeNet.Spin.valid (axis f) z)
    (t : opening f (relative f g z a) = 0) (u : aligned f (relative f g z a) ≤ 0) :
    z = flatten f g := by
  rw [opening,h.radial a,action_turn] at t
  rw [aligned,h.radial a,action_side] at u
  obtain ⟨m,n⟩ := solve h.equation (norm_pos h.first h.second) (Spine.edge_pos h.first)
    (d:=z.1) (c:=z.2) a t u
  exact Prod.ext m n

namespace Drive
variable {L : Linkage T} {U : Type} [TopologicalSpace U] {s t : U}
    {Q : ι → U → Placement} (R : Drive L s)

def child (i : ι) (x : U) :=
  relative (L.upper i) (L.lower i) (R.spin i x) (R.ok i x)

def Flat (L : Linkage T) (Q : ι → U → Placement) (t : U) : Prop :=
  ∀ i, i ≠ T.root →
    opening (transport (Q (T.parent i) t) (L.upper i)) (transport (Q i t) (L.lower i)) = 0 ∧
    aligned (transport (Q (T.parent i) t) (L.upper i)) (transport (Q i t) (L.lower i)) ≤ 0

theorem child_base (i : ι) (x : U) : (R.child i x).hi = (L.upper i).hi := by
  change coords (turnAt (L.d i) (R.spin i x) (L.o i) (point (L.lower i).hi)) = _
  rw [(L.joints i).hi]
  ext <;> simp [turnAt,Linkage.o,origin,SaddleKin.add,SaddleKin.sub,SaddleKin.transform,
    SaddleKin.sm,SaddleKin.cross,point,coords]

theorem child_world (e : R.Follows Q) (j : i ≠ T.root) (x : U) :
    transport (Q i x) (L.lower i) = transport (Q (T.parent i) x) (R.child i x) := by
  unfold transport
  congr 1
  · exact e i j x (point (L.lower i).apex)
  · exact e i j x (point (L.lower i).lo)
  · exact e i j x (point (L.lower i).hi)

private theorem rigid_open (a : g.hi = f.hi) (P : Placement)
    (m : opening (transport P f) (transport P g) = 0 ∧
      aligned (transport P f) (transport P g) ≤ 0) :
    opening f g = 0 ∧ aligned f g ≤ 0 := by
  simp only [opening,aligned,turn,side,edge,radial,transport,a,Blade.Joint.placed_pair] at m
  unfold opening aligned turn side edge radial
  rw [a]
  refine ⟨sq_eq_zero_iff.mp ?_,m.2⟩
  rw [← Blade.Joint.placed_triple P,m.1,zero_pow (by decide : 2 ≠ 0)]

theorem endpoint (e : R.Follows Q) (h : Flat L Q t) (i : ι) (j : i ≠ T.root) :
    R.spin i t = L.goal i := by
  have m := h i j
  rw [R.child_world e j] at m
  have b := rigid_open (R.child_base i t) _ m
  exact (L.joints i).unique (R.ok i t) b.1 b.2

#print axioms endpoint
end Drive
end TriangleTree.Book.Development
