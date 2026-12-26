import SolverPairedAdvance
import SolverPairedRoute

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
open Complexity SaddleShell SaddleShell.DividerMotion
open SaddleKin (V)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

section
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Twelve.Scale I r D} (A : Z.Joints S) (μ : ℝ)

theorem product (j : Tile I) :
    (steps Z j).reverse.foldl (fun v k => act (advance A.build μ k) v) (⟨0,0,0⟩ : V) =
      memory A.build μ j := by
  by_cases e : j = Scheme.root I
  · subst j
    rw [steps,Z.walk_root]
    rw [memory,dite_eq_left (show Scheme.root I = A.build.hub by rfl)]
    rfl
  obtain ⟨i,h⟩ := Z.predecessor j e
  have e : A.build.edge i j := h
  rw [show steps Z j = j :: steps Z i from Z.walk_edge _ _ h,
    List.reverse_cons,List.foldl_append,product i,List.foldl_cons,List.foldl_nil,
    advance_edge _ _ e,step _ _ e]
termination_by Z.grade j
decreasing_by exact (Z.rank h).le
end

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} {r D μ : Ω → ℝ} {Z : ∀ x, Scheme (I x)}
  {S : ∀ x, Twelve.Scale (I x) (r x) (D x)} {j : ∀ x, Tile (I x)}

theorem descend (A : ∀ x, (Z x).Joints (S x))
    {c : ∀ x, Tile (I x) → Word}
    (labels : Computes s (fun x => encodeList ((steps (Z x) (j x)).reverse.map (c x))))
    (d : ∀ a b, Scalar (Computes.extend s c)
      (fun y => advance (A y.1).build (μ y.1) y.2 a b)) :
    VectorData s (fun x => memory (A x).build (μ x) (j x)) := by
  have z := Scalar.zero s
  have h := matrix_run (c:=c) (l:=fun x => (steps (Z x) (j x)).reverse)
    (fun x k => advance (A x).build (μ x) k) labels d
    (show VectorData s (fun _ => (⟨0,0,0⟩ : V)) from ⟨z,z,z⟩)
  simp only [product] at h
  exact h

#print axioms product
#print axioms descend
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
