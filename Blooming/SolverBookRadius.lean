import SolverBookSpine
import SolverBookChange

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V sub sm)
open SaddleMount SaddleMount.DividerPose
open Pair (abs_prod)
open Backbone
variable {r σ z c : ℝ} {a b p : V}

structure Bounded (r : ℝ) (p : V) : Prop where
  x : |p.x| ≤ 2/r
  y : |p.y| ≤ 2/r
  z : |p.z| ≤ 2/r

theorem Change.bounded {q : V} {u i j : ℝ}
    (h : Change r σ p q u) (w : Initial r i j p) (v : DividerPose.Box r i j) :
    Bounded r q := by
  have y := (reach_large v.toSmall).1
  have eq : (2:ℝ)/r = 2*(1/r) := by ring
  constructor <;> rw [abs_le] <;> constructor
  · linarith only [abs_le.mp h.x,abs_le.mp w.x,abs_le.mp v.x,y,v.drop 39 0,v.drop 14 0,eq]
  · linarith only [abs_le.mp h.x,abs_le.mp w.x,abs_le.mp v.x,y,v.drop 39 0,v.drop 14 0,eq]
  · linarith only [abs_le.mp h.y,abs_le.mp w.y,abs_le.mp v.y,y,v.drop 39 0,v.drop 14 0,eq]
  · linarith only [abs_le.mp h.y,abs_le.mp w.y,abs_le.mp v.y,y,v.drop 39 0,v.drop 14 0,eq]
  · linarith only [abs_le.mp h.z,abs_le.mp w.z,y,v.drop 39 0,eq]
  linarith only [abs_le.mp h.z,abs_le.mp w.z,y,v.drop 39 0,eq]

theorem Bounded.short (f : Bounded r p) (h : Backbone r a b) :
    |(sub p a).x| ≤ 4*reach r ∧ |(sub p a).y| ≤ 4*reach r ∧ |(sub p a).z| ≤ 4*reach r := by
  have e := (reach_large h.toSmall).2.1
  have k : (6:ℝ)/r = 3*(2/r) := by ring
  have m := reach_pos h.pos
  simp only [sub]
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [h.ay,abs_le.mp h.ax,abs_le.mp h.az,abs_le.mp f.x,abs_le.mp f.y,abs_le.mp f.z,e,k,m]

theorem Bounded.arms (f : Bounded r p) (h : Backbone r a b) (σ z c : ℝ) :
    let H := spine a b σ z c
    |(H.first p).x| ≤ 8*reach r ∧ |(H.first p).y| ≤ 8*reach r ∧
    |(H.second p).x| ≤ 16*reach r ∧ |(H.second p).y| ≤ 16*reach r ∧
    |(H.second p).z| ≤ 16*reach r := by
  intro H
  have u := Lever.box h.unit
  obtain ⟨x,y,z⟩ := f.short h
  obtain ⟨a',b',c'⟩ := vector_bound u x y z
  have v := vector_bound u a' b' c'
  rw [show 8*reach r=2*(4*reach r) by ring,show 16*reach r=2*(2*(4*reach r)) by ring]
  exact ⟨a',b',v⟩

theorem Bounded.arm (f : Bounded r p) (h : Backbone r a b) (σ z c : ℝ) :
    |((spine a b σ z c).first p).z + moment a b| ≤ 4/r := by
  have u := Lever.box h.unit
  have g := abs_prod u.x f.y
  have k := abs_prod u.y f.x
  simp only [Pivot.first,spine,SaddleKin.cross,sub,moment]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp k,show (4:ℝ)/r=2*(2/r) by ring]

#print axioms Bounded.arms
#print axioms Bounded.arm
end TriangleTree.Book.Attach
