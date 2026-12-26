import SolverAddressCommon
import SolverContactRadiusCodes

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open SectionTerms (locus onVector)
open Param Param.Address SourceSpace
open scoped Classical
noncomputable section

structure Data (X : Type) where
  n : X → ℕ
  P : X → Term
  p : X → Poly
  compact : ∀ x, IsCompact (locus (n x) (P x))

variable {X : Type} (D : Data X)

def Data.listed (x : X) (z : Fin (D.n x) → ℝ) :=
  ∀ i, (D.p x).eval (z i) = 0

structure Task where
  x : X
  k : ℕ
  le : k ≤ D.n x
  z : Fin (D.n x) → ℝ
  w : Fin (D.n x) → ℝ
  start : z ∈ locus (D.n x) (D.P x)
  goal : w ∈ locus (D.n x) (D.P x)
  left : D.listed x z
  right : D.listed x w
  stop : Bool
  result : Bool

variable {D}

namespace Task
def rank (a : Task D) := if a.stop then 0 else D.n a.x - a.k

def base (a : Task D) := if a.stop then a.result else decide (a.z = a.w)

def query (a : Task D) : Query :=
  ⟨D.n a.x,D.P a.x,.var a.k,a.z,a.w,D.compact a.x,a.start,a.goal⟩

def success (a : Task D) := if a.stop then a.result = true else a.query.path

def finish (a : Task D) (b : Bool) : Task D := {a with stop := true, result := b}

theorem lt {a : Task D} (h : 0 < a.rank) : a.k < D.n a.x := by
  unfold rank at h
  split at h <;> omega

theorem running {a : Task D} (h : 0 < a.rank) : a.stop = false := by
  cases e : a.stop
  · rfl
  · simp [rank,e] at h
end Task

abbrev Live (D : Data X) := {a : Task D // 0 < a.rank}
abbrev Sweeps (D : Data X) := ∀ a : Live D, SweepData a.val.query

variable (d : Sweeps D) (a : Live D)

abbrev Port := Bits ((d a).w + 1)
def point (i : Port d a) := anchor (d a) i
def both (i j : Port d a) := allowed (d a) i ∧ allowed (d a) j
def save (i j : Port d a) := D.listed a.val.x (point d a i) ∧ D.listed a.val.x (point d a j)
def direct (i j : Port d a) :=
  body i = body j ∨ (both d a i j ∧ point d a i = point d a j)

def advance (i j : Port d a) (h : save d a i j) : Task D :=
  ⟨a.val.x,a.val.k + 1,Task.lt a.property,point d a i,point d a j,
    (anchor_mem (d a) i).1,(anchor_mem (d a) j).1,h.1,h.2,false,false⟩

def child (i j : Port d a) :=
  if direct d a i j then a.val.finish true
  else if h : both d a i j ∧ save d a i j then advance d a i j h.2
  else a.val.finish false

theorem keep (i j : Port d a) : (child d a i j).x = a.val.x := by
  unfold child
  split
  · rfl
  split <;> rfl

theorem down (i j : Port d a) : (child d a i j).rank < a.val.rank := by
  have h := a.property
  unfold child
  split
  · exact h
  split
  · have u := Task.lt h
    simp only [Task.rank,advance,Task.running h,Bool.false_eq_true,ite_false]
    omega
  · exact h

#print axioms down
end
end Bridge.Workspace.Relay
