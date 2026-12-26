import SolverBookDevelopmentTree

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

open Blade.Joint (line)
variable {U : Type} [TopologicalSpace U] {L : Linkage T}

structure Course (L : Linkage T) (s : U) (Q : ι → U → Placement) : Prop where
  cont : ∀ i, ContinuousAtPoints (Q i)
  initial : ∀ i p, (Q i s).f p = p
  agree : ∀ i, i ≠ T.root → ∀ t p, p = (L.upper i).lo ∨ p = (L.upper i).hi →
    (Q (T.parent i) t).f p = (Q i t).f p

structure Drive (L : Linkage T) (s : U) where
  spin : ι → U → Spin
  cont : ∀ i, Continuous (spin i)
  start : ∀ i, spin i s = 0
  ok : ∀ i t, FreeNet.Spin.valid (L.d i) (spin i t)

variable {s : U} {Q : ι → U → Placement}

namespace Drive
variable (R : Drive L s)

def pose (i : ι) (t : U) : Placement :=
  L.placed (fun j => R.spin j t) (fun j => R.ok j t) i

theorem moving (i : ι) : ContinuousAtPoints (R.pose i) :=
  L.opened R.spin R.cont R.ok i

theorem initial (i : ι) (p : Point) : (R.pose i s).f p = p :=
  L.begin_at (fun j => R.ok j s) R.start i p

theorem root (t : U) : R.pose T.root t = Clear.unaltered :=
  L.root (fun j => R.ok j t)

def Follows (Q : ι → U → Placement) : Prop :=
  ∀ i, i ≠ T.root → ∀ t p, (Q i t).f (coords p) =
    (Q (T.parent i) t).f (coords (turnAt (L.d i) (R.spin i t) (L.o i) p))

theorem rebase (e : R.Follows Q) (i : ι) (t : U) (p : Point) :
    (Q T.root t).f ((R.pose i t).f p) = (Q i t).f p := by
  by_cases h : i = T.root
  · rw [h,R.root]
    rfl
  rw [pose,L.parent _ h]
  change (Q T.root t).f ((R.pose (T.parent i) t).f
    (coords (turnAt (L.d i) (R.spin i t) (L.o i) (point p)))) = _
  rw [rebase e (T.parent i) t _]
  exact (e i h t (point p)).symm
termination_by T.rank i
decreasing_by exact T.drops i h

end Drive

theorem Linkage.hi (L : Linkage T) (i : ι) : line (L.d i) (L.o i) 0 = (L.upper i).hi := by
  ext <;> simp [line,Linkage.o,origin,SaddleKin.add,SaddleKin.sm,point,coords]

theorem Linkage.lo (L : Linkage T) (i : ι) : line (L.d i) (L.o i) 1 = (L.upper i).lo := by
  ext <;> simp [line,Linkage.d,Linkage.o,axis,origin,Spine.edge,SaddleKin.add,SaddleKin.sm,
    point,coords]

theorem Linkage.length (L : Linkage T) (i : ι) : 0 < SaddleKin.sq (L.d i) :=
  Spine.edge_pos (L.joints i).first

theorem zero_valid (d : V) : FreeNet.Spin.valid d 0 := by simp [FreeNet.Spin.valid]

theorem zero_move (d o p : V) : turnAt d 0 o p = p := by
  ext <;> simp [turnAt,SaddleKin.transform,SaddleKin.sm,SaddleKin.add,SaddleKin.sub]

namespace Course
variable [PreconnectedSpace U] (w : Course L s Q)
include w

theorem relative (i : ι) :
    ∃ f : U → Spin, Continuous f ∧ f s = 0 ∧ (∀ t, FreeNet.Spin.valid (L.d i) (f t)) ∧
      (i ≠ T.root → ∀ t p, (Q i t).f (coords p) =
        (Q (T.parent i) t).f (coords (turnAt (L.d i) (f t) (L.o i) p))) := by
  by_cases h : i = T.root
  · exact ⟨fun _ => 0,continuous_const,rfl,fun _ => zero_valid _,fun e => (e h).elim⟩
  obtain ⟨f,u,v,k⟩ := Blade.Joint.extract (w.cont (T.parent i)) (w.cont i)
    (L.length i) (o:=L.o i) (s:=s) zero_ne_one
    (fun t => by rw [L.hi]; exact w.agree i h t _ (.inr rfl))
    (fun t => by rw [L.lo]; exact w.agree i h t _ (.inl rfl))
    (zero_valid _) (fun _ => by rw [w.initial,w.initial,zero_move])
  exact ⟨f,u,v,fun t => (k t).1,fun _ t => (k t).2⟩

theorem extract : ∃ R : Drive L s, R.Follows Q := by
  choose f u v g k using w.relative
  exact ⟨⟨f,u,v,g⟩,k⟩

#print axioms extract
#print axioms Drive.rebase
end Course
end TriangleTree.Book.Development
