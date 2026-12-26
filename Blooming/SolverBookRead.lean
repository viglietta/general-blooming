import SolverBookTrack
import SolverShellShiftFlags

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)

variable {Ω : Type} {s : Ω → Word} {n k : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)}

structure Access (s : Ω → Word) (G : ∀ x, Incidence (E x) (n x)) : Prop where
  edges : Listed s E
  rank : Count (Computes.extend s (labels E)) (fun y => (G y.1).rank y.2)
  prob : Scalar (Computes.extend s (labels E)) (fun y => (G y.1).p y.2)

theorem total_cost (a : Listed s E) (f : ∀ x, E x → ℝ)
    (u : Scalar (Computes.extend s (labels E)) (fun y => f y.1 y.2)) :
    Scalar s (fun x => ∑ e, f x e) := by
  apply (Scalar.list_sum (l:=fun x => Serial.list (E x)) (c:=labels E) (f:=f) a.words u).change
  intro x
  have h : (Serial.list (E x)).toFinset = univ := by
    ext j
    exact iff_of_true (List.mem_toFinset.mpr (Serial.total j)) (mem_univ _)
  exact (List.sum_toFinset (f x) (Serial.nodup _)).symm.trans
    (congrArg (fun t : Finset (E x) => ∑ j ∈ t, f x j) h)

namespace Access
variable (a : Access s G) (h : Count s k)
include a h

theorem weight : Scalar s (fun x => mass (G x).p (G x).rank (k x)) :=
  total_cost a.edges (fun x e => if (G x).rank e = k x then (G x).p e else 0)
    (Scalar.branch (Count.eq a.rank (h.weaken (labels E))) a.prob (Scalar.zero _))

theorem initial (f : Ω → ℕ → ℝ)
    (u : Scalar (Computes.extend s (labels E)) (fun y => f y.1 ((G y.1).rank y.2))) :
    Scalar s (fun x => ∑ i ∈ range (k x), mass (G x).p (G x).rank i * f x i) := by
  have t := Scalar.branch (Count.lt a.rank (h.weaken (labels E))) (a.prob.mul u) (Scalar.zero _)
  have b := total_cost a.edges (fun x e =>
    if (G x).rank e < k x then (G x).p e * f x ((G x).rank e) else 0) t
  exact b.change fun x => ((G x).initial_sum _ _).symm

#print axioms weight
#print axioms initial
end Access
end TriangleTree.Book.Attach
