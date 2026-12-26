import SolverDeformCurve
import SolverDeformAdjust

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} {p q : α → Point} {s : ℝ}

structure Marks (α : Type) where
  a : α
  b : α
  c : α
  d : α
  t : α → ℝ
  inj : Function.Injective t
  first : t a = 0
  second : t b = 1
  third : t c = 2
  fourth : t d = 3

namespace Marks

def reference (M : Marks α) (p : α → Point) :=
  fun i => curve (p M.a) (p M.b) (p M.c) (p M.d) (M.t i)

def Anchored (M : Marks α) (p : α → Point) :=
  orient (p M.a) (p M.b) (p M.c) (p M.d) ≠ 0

def Same (M : Marks α) (p q : α → Point) :=
  q M.a = p M.a ∧ q M.b = p M.b ∧ q M.c = p M.c ∧ q M.d = p M.d

variable (M : Marks α)
theorem fixes (p : α → Point) : M.Same p (M.reference p) := by
  unfold Same reference
  rw [M.first,M.second,M.third,M.fourth]
  exact knots ..

theorem unaligned (h : M.Anchored p) : General (M.reference p) := by
  intro i hi
  obtain ⟨a,b,c,d,e,f⟩ := hi
  exact curve_ok h (M.inj.ne a) (M.inj.ne b) (M.inj.ne c)
    (M.inj.ne d) (M.inj.ne e) (M.inj.ne f)

variable [Fintype α] {δ : ℝ}

def removeFlat (p : α → Point) (δ : ℝ) :=
  adjusted p (M.reference p) δ

theorem removed (h : M.Anchored p) (a : 0 < δ) :
    General (M.removeFlat p δ) ∧ (∀ i, dist (M.removeFlat p δ i) (p i) < δ) ∧
    M.Same p (M.removeFlat p δ) := by
  obtain ⟨x,y,z⟩ := adjustment (M.unaligned h) p a
  obtain ⟨A,B,C,D⟩ := M.fixes p
  exact ⟨x,y,z _ A,z _ B,z _ C,z _ D⟩

#print axioms removed
end Marks
end TriangleTree.Deform
