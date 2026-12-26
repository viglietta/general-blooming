import CompileBranches
import CompileStreamLoop

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones concat concat_spec concat_poly range_spec)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open Sweep
open Computes

variable {X : Type} {s : X → Word} {V : X → Type} {m : X → ℕ}
    (e : ∀ x, V x ≃ Fin (m x)) {n : ℕ}

theorem step_machine {p : ∀ x, Block (V x) (n+1)}
    (a : Computes s (fun x => stream (affine (e x)) (p x))) :
    Computes s (fun x => stream (affine (e x)) (step (p x))) := by
  have ls := (a.map atomStream_poly).change fun x => atomStream_ok _ (p x)
  let c := fun x => affine (n:=n+1) (e x)
  have b := branch_machine (fun y : Σ x, Line (V x) (n+1) => e y.1)
    (p:=fun y => p y.1) (a.weaken c) (fun y => y.2) (inner s c)
  simp only [undecorate]
  exact orList (fun x => branchTest (p x)) (fun x => Test.subst leftTest (p x)) ls b
    (left_machine e a)

theorem project_machine (k : ℕ) (p : ∀ x, Block (V x) k)
    (a : Computes s (fun x => stream (affine (e x)) (p x))) :
    Computes s (fun x => stream (term (e x)) (project k (p x))) := by
  induction k with
  | zero => exact base_machine e a
  | succ k ih => exact ih (fun x => step (p x)) (step_machine e a)

theorem forall_machine {p : ∀ x, Block (V x) n}
    (a : Computes s (fun x => stream (affine (e x)) (p x))) :
    Computes s (fun x => form (e x) (forallBlock (p x))) := by
  have h := (project_machine e n (fun x => Test.neg (p x)) a.negate).negate
  exact (h.map finishStream_poly).change fun _ => finishStream_ok _ _

#print axioms step_machine
#print axioms project_machine
#print axioms forall_machine
end FiniteDrawing.Compile.Serial
