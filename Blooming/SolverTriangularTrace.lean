import SolverTriangularPinned
import SolverTriangularSymbolic
import SolverTriangularPrefix

namespace Bridge.Workspace.Triangular.Menu
open BoxCut (projectTo)
open FiniteDrawing.FiniteZero.Thom
open Complexity
open Bridge.Emit (ones)
noncomputable section

variable {n : ℕ}

def Trace (m : Book n) (y : Fin n → ℝ) :=
  ∀ i, (m i).Root (projectTo i.isLt.le y) (y i)

def Pins (m : Book n) (k : Fin n) (z : Fin k.val → ℝ) :=
  ∀ i : Fin n, ∀ lt : i.val < k.val,
    (m i).Root (projectTo lt.le z) (z ⟨i.val,lt⟩)

def Includes (m l : Book n) :=
  ∀ i z v, (l i).Root z v → (m i).Root z v

def Captures (m : Book n) (p : Poly) :=
  ∀ k z, Pins m k z → ∀ t, (m k).Root z t → p.eval t = 0

variable {m l : Book n} {p : Poly} {k : Fin n} {y : Fin n → ℝ} {z : Fin k.val → ℝ}

theorem Trace.pins (h : Trace m y) (k : Fin n) :
    Pins m k (projectTo k.isLt.le y) := fun i _ => h i

theorem Trace.mono (h : Trace l y) (hml : Includes m l) : Trace m y :=
  fun i => hml i _ _ (h i)

theorem Captures.trace (h : Captures m p) (hy : Trace m y) (i : Fin n) :
    p.eval (y i) = 0 := h i _ (hy.pins i) _ (hy i)

theorem Pins.prefix (h : Pins m k z) :
    Prefix m (Symbolic.extend z) k.val := by
  intro i lt
  have e : prev i.val (Symbolic.extend z) = projectTo lt.le z := by
    funext l
    simp [prev,Symbolic.extend,projectTo,l.isLt.trans lt]
  rw [e,Symbolic.extend,dite_eq_left lt]
  exact h i lt

theorem capture {X : Type} {s : X → Word} {d : X → ℕ} {b : ∀ x, Book (d x)}
    (hd : Space s (fun x => ones (d x))) (pos : ∀ x, 0 < d x) (hb : Pages s b) :
    ∃ q D, RootList s q D ∧ ∀ x, Captures (b x) (q x) := by
  obtain ⟨q,D,hq,ok⟩ := cover hd pos hb
  refine ⟨q,D,hq,fun x k z hz t ht => ?_⟩
  have e : prev k.val (Symbolic.extend z) = z := by
    funext l
    simp [prev,Symbolic.extend,l.isLt]
  exact ok x _ k hz.prefix _ (by rwa [e])

#print axioms capture
#print axioms Captures.trace
end
end Bridge.Workspace.Triangular.Menu
