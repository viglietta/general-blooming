import SolverBookDevelopmentCourse
import SolverFanMeshMass
import SolverBookStable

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

open Deform (Gap Allowed place total)
open FanSample.Deck (vertices)
open Output (data polygon_data)
open SaddleShell (ContactPolicy)
open FiniteDrawing (Motion polygon legal)
variable {L : Linkage P.toRooted} {q : α → Point} {f g : ι → Face}
    {tag : α → ι} {U : Type} [TopologicalSpace U] {s : U} {R : Drive L s}

structure Marked (P : Patch ι α) (L : Linkage P.toRooted) (q : α → Point)
    (tag : α → ι) (f : ι → Face) : Prop extends Pins P L q where
  incident : ∀ j, j ∈ P.corners (tag j)
  names : ∀ i, vertices (f i) = q '' (P.corners i)

namespace Marked
def atTime (R : Drive L s) (tag : α → ι) (q : α → Point) (x : U) (i : α) :=
  (R.pose (tag i) x).f (q i)

variable [Fintype α] (h : Marked P L q tag f)
include h

theorem address (R : Drive L s) (i : ι) (p : Point)
    (a : p ∈ convexHull ℝ (vertices (f i))) :
    ∃ u : α → ℝ, Allowed (Set.range P.corners) u ∧ total u = 1 ∧
      ∀ x, place (atTime R tag q x) u = (R.pose i x).f p := by
  rw [h.names] at a
  suffices b : convexHull ℝ (q '' P.corners i) ⊆
      {p | ∃ u : α → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j ∉ P.corners i, u j = 0) ∧
        total u = 1 ∧ ∀ x, place (atTime R tag q x) u = (R.pose i x).f p} by
    obtain ⟨u,w,z,e,r⟩ := b a
    exact ⟨u,⟨w,P.corners i,⟨i,rfl⟩,z⟩,e,r⟩
  refine convexHull_min ?_ ?_
  · rintro _ ⟨j,m,rfl⟩
    refine ⟨fun k => if j = k then 1 else 0,fun k => by dsimp only; split <;> simp,
      fun k o => by simp [show j ≠ k by rintro rfl; contradiction],by simp [total],?_⟩
    intro x
    simp [place,ite_smul]
    exact h.toPins.agree (fun k => R.ok k x) (h.incident j) m
  rintro p ⟨u,b,z,d,v⟩ r ⟨w,k,y,c,n⟩ t l m e g
  refine ⟨fun j => t*u j+l*w j,
    fun j => add_nonneg (mul_nonneg m (b j)) (mul_nonneg e (k j)),
    fun j a => by simp [z j a,y j a],?_,?_⟩
  · simp only [total,Finset.sum_add_distrib,← Finset.mul_sum] at d c ⊢
    rw [d,c,mul_one,mul_one,g]
  intro x
  simp only [place,add_smul,Finset.sum_add_distrib,← Finset.smul_sum,mul_smul] at v n ⊢
  rw [v x,n x,show t = 1-l by linarith only [g]]
  exact ((R.pose i x).affine _ _ _).symm

variable {x : U} {d : ℝ}

theorem preserve (a : Gap (Set.range P.corners) (atTime R tag q x) d) (w : 0 < d)
    (i j : ι) {p r : Point} (u : p ∈ polygon (data f g) i) (v : r ∈ polygon (data f g) j)
    (e : (R.pose i x).f p = (R.pose j x).f r) (y : U) :
    (R.pose i y).f p = (R.pose j y).f r := by
  rw [polygon_data] at u v
  obtain ⟨b,m,l,c⟩ := h.address R i p u
  obtain ⟨z,k,n,o⟩ := h.address R j r v
  have d := a.mass_unique w m k (l.trans n.symm) ((c x).trans (e.trans (o x).symm))
  rw [← c y,← o y,d]

theorem original (a : Gap (Set.range P.corners) (atTime R tag q x) d) (w : 0 < d)
    (i j : ι) {p r : Point} (u : p ∈ polygon (data f g) i) (v : r ∈ polygon (data f g) j)
    (e : (R.pose i x).f p = (R.pose j x).f r) : p = r := by
  have z := h.preserve a w i j u v e s
  rw [R.initial,R.initial] at z
  exact z

#print axioms address
#print axioms preserve
end Marked
end TriangleTree.Book.Development
