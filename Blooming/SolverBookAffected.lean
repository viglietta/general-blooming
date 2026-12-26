import SolverBookScaled
import KinematicPanel

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Balance.Zigzag SaddleKin

variable {n : ℕ} {X : Type} [DecidableEq X] (e : X ≃ Fin n)
    (C : Balance.Chain n) (d : Side) (α : Cut n → ℝ) (x : X)

def incoming : List (Cut n) :=
  (List.finRange (n-1)).filter fun j => decide (x ∈ pull e (whole j))

theorem incoming_iff {j : Cut n} : j ∈ incoming e x ↔ x ∈ pull e (whole j) := by
  simp [incoming]

theorem incoming_count : (incoming e x).length ≤ n := by
  apply (List.length_filter_le _ _).trans
  simp

theorem incoming_nodup : (incoming e x).Nodup :=
  (List.nodup_finRange _).filter _

def response (j : Cut n) := 2 * (d.base 1 * (α j * lever e C j x))

theorem incoming_sum :
    ((incoming e x).map (response e C d α x)).sum =
      2 * (d.base 1 * SaddleMount.AcyclicStress.lift (lever e C) α x) := by
  have eq : (incoming e x).toFinset = univ.filter (fun j => x ∈ pull e (whole j)) := by
    ext j
    rw [List.mem_toFinset,incoming_iff,mem_filter,and_iff_right (mem_univ _)]
  rw [← List.sum_toFinset _ (incoming_nodup e x),eq,sum_filter]
  simp only [SaddleMount.AcyclicStress.lift,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : x ∈ pull e (whole j)
  · simp only [ite_eq_left h,response]
  simp [lever,h]

#print axioms incoming_sum
end TriangleTree.Book.Attach
