import SolverBookDevelopMesh
import SolverBookDevelopmentDrive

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

open Deform (Gap)
open Output (data)
open SaddleShell (ContactPolicy)
open FiniteDrawing (Motion polygon legal)
variable [Fintype α] {L : Linkage P.toRooted} {q : α → Point} {f g : ι → Face}
    {tag : α → ι} {U : Type} [TopologicalSpace U] {s : U} {R : Drive L s} {X : ℝ → U}

structure Trace (R : Drive L s) (q : α → Point) (tag : α → ι)
    (f g : ι → Face) (X : ℝ → U) : Prop extends Marked P L q tag f where
  continuous : Continuous X
  source : X 0 = s
  target : ∀ i, g i = transport (R.pose i (X 4)) (f i)
  clear : ∀ y : ℝ, 0 < y → y ≤ 4 →
    ∃ d, 0 < d ∧ Gap (Set.range P.corners) (Marked.atTime R tag q (X y)) d

namespace Trace
variable (h : Trace (P:=P) R q tag f g X)

include h

theorem finish (i : ι) (v : Point × Point) (u : v ∈ data f g i) :
    (R.pose i (X 4)).f v.1 = v.2 := by
  simp only [data,Output.row,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl <;> rw [h.target] <;> rfl

theorem tracks (i j : ι) {p r : Point} (u : p ∈ polygon (data f g) i)
    (v : r ∈ polygon (data f g) j) {y : ℝ} (a : 0 < y) (b : y ≤ 4)
    (e : (R.pose i (X y)).f p = (R.pose j (X y)).f r) (z : U) :
    (R.pose i z).f p = (R.pose j z).f r := by
  obtain ⟨d,w,k⟩ := h.clear y a b
  exact h.toMarked.preserve k w i j u v e z

theorem safe (c : ContactPolicy) (i j : ι) {p r : Point} (u : p ∈ polygon (data f g) i)
    (v : r ∈ polygon (data f g) j) {y : ℝ} (a : y ∈ Set.Icc (0:ℝ) 4)
    (e : (R.pose i (X y)).f p = (R.pose j (X y)).f r) : legal (data f g) c i j p r := by
  have w : p = r := by
    rcases a.1.eq_or_lt with l|l
    · rw [← l,h.source,R.initial,R.initial] at e
      exact e
    have d := h.tracks i j u v l a.2 e s
    rw [R.initial,R.initial] at d
    exact d
  subst r
  cases c with
  | original => rfl
  | openFaces => exact fun _ k => k i u

def motion (h : Trace (P:=P) R q tag f g X) (c : ContactPolicy) : Motion (data f g) c where
  send i p t := (R.pose i (X t)).f p
  continuous i p _ := (R.moving i p).comp h.continuous
  start i p _ := by rw [h.source,R.initial]
  finish := h.finish
  rigid i p _ r _ t _ := (R.pose i (X t)).rigid p r
  retains i j _ u v e t _ := h.tracks i j u v (by norm_num) le_rfl e (X t)
  safe i j _ u _ v _ a e := h.safe c i j u v a e

theorem strict (c : ContactPolicy) : (h.motion c).Strict := by
  intro i j p u r v t y z
  exact ⟨fun e => h.tracks i j u v z y.2 e (X 4),
    fun e => h.tracks i j u v (by norm_num) le_rfl e (X t)⟩

theorem feasible (c : ContactPolicy) (b : Bool) :
    ExplicitFile.feasible (data f g) c b := ⟨h.motion c,fun _ => h.strict c⟩

#print axioms strict
#print axioms feasible
end Trace
end TriangleTree.Book.Development
