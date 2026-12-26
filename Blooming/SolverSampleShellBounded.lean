import SolverSampleShellAllowance

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels Listed)
open Output (family)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

variable {X : Type} {s : X → Word} {n : X → ℕ}

namespace Polygon.Read
variable {P : ∀ x, Polygon (n x)} (a : Polygon.Read s P)
    (i j : ∀ x, Fin (n x+1))
    (u : Count s (fun x => (i x).val)) (v : Count s (fun x => (j x).val))
include a

include u v in
theorem gap : Scalar s (fun x =>
    ((P x).normal (i x) 0).slack ((P x).p (j x)).1 ((P x).p (j x)).2 0) := by
  have L := a.normal i u (fun _ => 0)
  have g := a.at_node id (Computes.source s) i u
  have h := a.at_node id (Computes.source s) j v
  have t := (L.fst.mul g.fst).add (L.snd.mul g.snd)
  exact (((t.add ((Scalar.zero s).mul (Scalar.zero s))).sub (L.fst.mul h.fst)).sub
    (L.snd.mul h.snd))

include u in
theorem turn_read : Scalar s (fun x =>
    |((P x).normal (i x-1) 0).det ((P x).normal (i x) 0)|) :=
  read_abs ((a.normal (fun x => i x-1) (Count.prevIndex a.size i u) (fun _ => 0)).det
    (a.normal i u (fun _ => 0)))

include u v in
theorem vertex_allowance : Allowance s (fun x t => j x ≠ i x → j x ≠ i x+1 →
    t ≤ ((P x).normal (i x) 0).slack ((P x).p (j x)).1 ((P x).p (j x)).2 0) := by
  have h : Flag s (fun x => j x ≠ i x ∧ j x ≠ i x+1) :=
    ((Flag.eq v u).neg.both (Flag.eq v (Count.nextIndex a.size i u)).neg).iff
      (fun x => by simp only [Fin.ext_iff,ne_eq])
  refine Allowance.of_read (Scalar.branch h.run (a.gap i j u v) (Scalar.one s)) ?_ ?_
  · intro x
    split
    · rename_i w
      exact (P x).strict_slack (i x) (j x) 0 w.1 w.2
    exact one_pos
  intro x t _ l g b
  rwa [ite_eq_left ⟨g,b⟩] at l

include u in
theorem edge_allowance : Allowance s (fun x t =>
    t ≤ |((P x).normal (i x-1) 0).det ((P x).normal (i x) 0)| ∧
    ∀ j, j ≠ i x → j ≠ i x+1 →
      t ≤ ((P x).normal (i x) 0).slack ((P x).p j).1 ((P x).p j).2 0) := by
  apply Allowance.both
  · exact Allowance.of_read (a.turn_read i u)
      (fun x => (P x).angle_pos (i x) 0 0) (fun _ _ _ h => h)
  let c := labels (fun x => Fin (n x+1))
  apply Allowance.every (Listed.fin a.size) (R:=fun x j t => j ≠ i x → j ≠ i x+1 →
    t ≤ ((P x).normal (i x) 0).slack ((P x).p j).1 ((P x).p j).2 0)
  exact (a.lift Sigma.fst (Computes.outer s c)).vertex_allowance
    (fun y => i y.1) (fun y => y.2) (u.weaken c) (Computes.inner s c)

theorem allowance : Allowance s (fun x t => (P x).Fits t) := by
  let c := labels (fun x => Fin (n x+1))
  have h := (a.lift Sigma.fst (Computes.outer s c)).edge_allowance
    (fun y => y.2) (Computes.inner s c)
  refine ((Allowance.small s).both (Allowance.every (Listed.fin a.size)
    (R:=fun x i t => t ≤ |((P x).normal (i-1) 0).det ((P x).normal i 0)| ∧
      ∀ j, j ≠ i → j ≠ i+1 →
        t ≤ ((P x).normal i 0).slack ((P x).p j).1 ((P x).p j).2 0) h)).mono ?_
  intro x t l
  exact ⟨l.1,fun i => (l.2 i).1,fun i => (l.2 i).2⟩

#print axioms allowance
end Polygon.Read
end TriangleTree.Book.Jacket
