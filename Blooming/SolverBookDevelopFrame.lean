import SolverBookDevelopmentBudget
import SolverDeformBall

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

open Deform (Gap total place)
open SaddleShell (mix3)
open Blade.Joint.Error (Close)
namespace Frame
variable (E : Placement)

def linear (p : Point) := E.f p-E.f 0

theorem add (p q : Point) : linear E (p+q) = linear E p + linear E q := by
  have a := E.affine (0:Point) (p+q) (1/2)
  rw [show mix3 0 (p+q) (1/2) = mix3 p q (1/2) by
    ext <;> simp [mix3] <;> ring,E.affine] at a
  have c := congrArg (fun x : Point => x.1) a
  have d := congrArg (fun x : Point => x.2.1) a
  have e := congrArg (fun x : Point => x.2.2) a
  simp [mix3] at c d e
  ext <;> simp [linear] <;> linarith only [c,d,e]

theorem smul (r : ℝ) (p : Point) : linear E (r • p) = r • linear E p := by
  have a := E.affine (0:Point) p r
  rw [show mix3 0 p r = r • p by ext <;> simp [mix3]] at a
  rw [linear,a,linear]
  ext <;> simp [mix3] <;> ring

variable [Fintype α] {p : α → Point} {u : α → ℝ} {Γ : Set (Set α)} {d : ℝ}

theorem sum (a : total u = 1) : place (E.f ∘ p) u = E.f (place p u) := by
  have h (s : Finset α) :
      linear E (∑ i ∈ s, u i • p i) = ∑ i ∈ s, u i • linear E (p i) := by
    induction s using Finset.induction_on with
    | empty => simp [linear]
    | @insert i s m ih =>
      rw [Finset.sum_insert m,Finset.sum_insert m,add,smul,ih]
  have l := h Finset.univ
  change ∑ i, u i = 1 at a
  simp only [linear,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,a,one_smul] at l
  exact (sub_left_inj.mp l).symm

theorem gap (h : Gap Γ (E.f ∘ p) d) : Gap Γ p (d/2) := by
  intro u v a b m y z
  have r := h _ _ a b m y z
  rw [sum E y,sum E z] at r
  have s := to_dist ((from_dist (le_rfl : dist (place p u) (place p v) ≤ _)).pushed E)
  linarith only [s,r]

end Frame

namespace Drive
open Deform (Gap)
variable {U : Type} [TopologicalSpace U] [Fintype α] {Γ : Set (Set α)} {Q : ι → U → Placement} {tag : α → ι}

theorem rooted_gap {L : Linkage T} {s : U} {R : Drive L s} (e : R.Follows Q)
    (p : α → Point) {x : U} {d : ℝ} (h : Gap Γ (fun j => (Q (tag j) x).f (p j)) d) :
    Gap Γ (fun j => (R.pose (tag j) x).f (p j)) (d/2) := by
  apply Frame.gap (Q T.root x)
  simpa only [Function.comp_def,R.rebase e] using h

end Drive
#print axioms Drive.rooted_gap
end TriangleTree.Book.Development
