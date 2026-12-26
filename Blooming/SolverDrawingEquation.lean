import SolverGridMachine
import SolverReadFile

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Bridge.Workspace Complexity
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n : X → ℕ} {f : X → Formula}

theorem order_space (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Short s (fun x => orderBound (n x) (f x)) :=
  (Jet.limit_space hf).succ.radixPow (hn.unaryAdd hf.testUnaryLength)

theorem formula_equation (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits))
    (i : ∀ x, Index (n x) (f x)) (hi : Short s (fun x => slot (n x) (f x) (i x))) :
    ∃ g, IntFamily s g ∧ ∀ x,
      (∃ b : Fin (orderBound (n x) (f x)+1), g x b.val ≠ 0) ∧
      ∀ z ∈ sampleSet (n x) (f x), (∑ b : Fin (orderBound (n x) (f x)+1),
        (g x b.val : ℝ) * (z (i x))^b.val) = 0 :=
  equation_of_values (hn.unaryAdd hf.testUnaryLength) (Jet.limit_space hf)
    (F := fun x => Jet.sample (n x) (f x)) (Jet.sample_space hn hf)
    (fun _ => Jet.gridValues _ _) i hi

#print axioms formula_equation
end FiniteDrawing.FiniteZero.Reciprocal

namespace FiniteDrawing.Compile
open Bridge.Workspace Bridge.Emit Complexity SaddleShell
open FiniteZero.Reciprocal Signs
open ConvexUnfolding

structure AxisRequest (r : ContactPolicy) (t : Bool) where
  w : Word
  i : Index (wordSpace r t w).dimension (wordSpace r t w).formula

namespace AxisRequest
variable {r : ContactPolicy} {t : Bool}

def dim (a : AxisRequest r t) := (wordSpace r t a.w).dimension
def body (a : AxisRequest r t) := (wordSpace r t a.w).formula
def code (a : AxisRequest r t) := pairWords a.w (ones (slot a.dim a.body a.i))

theorem equations (r : ContactPolicy) (t : Bool) :
    Short (code (r:=r) (t:=t)) (fun a => orderBound a.dim a.body) ∧
    ∃ g, IntFamily (code (r:=r) (t:=t)) g ∧ ∀ a,
      (∃ b : Fin (orderBound a.dim a.body+1), g a b.val ≠ 0) ∧
      ∀ z ∈ sampleSet a.dim a.body, (∑ b : Fin (orderBound a.dim a.body+1),
        (g a b.val : ℝ) * (z a.i)^b.val) = 0 := by
  have h : Space (code (r:=r) (t:=t))
      (fun a => pairWords a.w (ones (slot a.dim a.body a.i))) := Space.id _
  have n := (wordDimension_space r t id).lift AxisRequest.w h.fstField
  have f := (wordFormula_space r t id).lift AxisRequest.w h.fstField
  exact ⟨order_space n f,formula_equation n f AxisRequest.i (Short.ofUnary h.sndField)⟩

#print axioms equations
end AxisRequest
end FiniteDrawing.Compile
