import SolverTriangularSpec

namespace Bridge.Workspace.Triangular.BoxCut
open LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary (feasible)
open SectionTerms (onVector energy energy_zero)
open BoxSyntax (params vars DataP Spatial base Spec)
open BoxBoundary (region familyRegion box_eq)
noncomputable section

variable {n k : ℕ}

def domain (n : ℕ) (P : Term) (z : Fin k → ℝ) := {x | run n P z x = 0}

theorem plain_region (n : ℕ) (P t : Term) (z : Fin k → ℝ) :
    feasible (fun p : Fin (n+2) → ℝ =>
      BoxSyntax.cost n 0 k (plain n k P) (height n k t) (join (params n k) z p)) =
        region (domain n P z) (onVector n t) := by
  ext p
  let q := join (params n k) z p
  have eq : {x | ∃ _a : Fin 0 → ℝ, run n P (tail (n+2) k q) x = 0} = domain n P z := by
    ext x
    have top : tail (n+2) k q = z := tail_join le_rfl p z
    simp [top,domain]
  have same (j : ℕ) (hj : j < n+1) : Formula.extend q j = Formula.extend p j :=
    join_low (d:=params n k) (by unfold params; omega) p z j (by omega)
  change q ∈ feasible (BoxSyntax.cost n 0 k (plain n k P) (height n k t)) ↔ _
  rw [(plain_spec n k P t).feasible_iff,eq,box_eq _ same]
  have val : q ⟨n+1,by unfold params; omega⟩ = p ⟨n+1,by omega⟩ := by simp [q,join]
  rw [val]
  rfl

theorem double_region (n : ℕ) (P t : Term) (z : Fin k → ℝ) :
    feasible (fun p : Fin (n+n+3) → ℝ =>
      BoxSyntax.cost (n+n) 0 (1+k) (double n k P t) (distance n k)
        (join (params (n+n) (1+k)) z p)) =
      familyRegion (pairSet (domain n P z) (onVector n t)) (pairedCost n) := by
  ext p
  let q := join (params (n+n) (1+k)) z p
  have lev : level q = p ⟨n+n+2,by omega⟩ := by simp [level,q,join]
  have top : tail (n+n+3) k q = z := tail_join (by unfold params; omega) p z
  have eq : {x | ∃ _a : Fin 0 → ℝ, energy (run n P (tail (n+n+3) k q))
      (onVector n t) (level q) x = 0} =
      pairSet (domain n P z) (onVector n t) (p ⟨n+n+2,by omega⟩) := by
    ext x
    simp [top,lev,energy_zero,domain]
  have same (j : ℕ) (hj : j < n+n+1) : Formula.extend q j = Formula.extend p j :=
    join_low (d:=params (n+n) (1+k)) (by unfold params; omega) p z j (by omega)
  change q ∈ feasible (BoxSyntax.cost (n+n) 0 (1+k) (double n k P t) (distance n k)) ↔ _
  rw [(double_spec n k P t).feasible_iff,eq,box_eq _ same]
  have val : q ⟨n+n+1,by unfold params; omega⟩ = p ⟨n+n+1,by omega⟩ := by
    simp [q,join,show n+n+1 < n+n+3 by omega]
  rw [val]
  rfl

#print axioms plain_region
#print axioms double_region
end
end Bridge.Workspace.Triangular.BoxCut
