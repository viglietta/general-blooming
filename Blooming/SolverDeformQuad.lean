import SolverDeformExpansion
import SolverDeformMatrix

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} {p q : α → Point} {s : ℝ}

abbrev Four (α : Type) := α × α × α × α
namespace Four
def distinct (i : Four α) :=
  i.2.1 ≠ i.1 ∧ i.2.2.1 ≠ i.1 ∧ i.2.2.2 ≠ i.1 ∧
  i.2.2.1 ≠ i.2.1 ∧ i.2.2.2 ≠ i.2.1 ∧ i.2.2.2 ≠ i.2.2.1

def edges (p : α → Point) (i : Four α) : Vectors :=
  ⟨p i.2.1 - p i.1,p i.2.2.1 - p i.1,p i.2.2.2 - p i.1⟩

def test (p : α → Point) (i : Four α) :=
  orient (p i.1) (p i.2.1) (p i.2.2.1) (p i.2.2.2)

def fee (p q : α → Point) (i : Four α) := (edges p i).cost (edges (q-p) i)
end Four

def interpolate (p q : α → Point) (s : ℝ) (i : α) :=
  p i + s • (q i - p i)

def General (p : α → Point) := ∀ i : Four α, Four.distinct i → Four.test p i ≠ 0

theorem interpolate_fixed {i : α} (h : q i = p i) :
    interpolate p q s i = p i := by simp [interpolate,h]

theorem time_test (p q : α → Point) (s : ℝ) (i : Four α) :
    Four.test (interpolate p q s) i =
    (Four.edges p i).atTime (Four.edges (q-p) i) s := by
  have e (x y : α) : interpolate p q s x - interpolate p q s y =
      p x - p y + s • ((q-p) x - (q-p) y) := by
    simp only [interpolate,Pi.sub_apply,smul_sub]
    abel
  simp only [Four.test,orient,e,Four.edges,Vectors.atTime]

theorem generic_step (t : General q) (a : 0 < s)
    (b : ∀ i : Four α, s * Four.fee p q i < 1) : General (interpolate p q s) := by
  intro i h
  rw [time_test]
  apply Vectors.avoids a (b i)
  rw [← time_test,show interpolate p q 1 = q by funext x; simp [interpolate]]
  exact t i h

#print axioms generic_step
end TriangleTree.Deform
