import SolverProductMatrix
import SolverProductRound
import SolverProductBounds

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open FiniteDrawing.Compile.Serial (Computes)
open Physical
noncomputable section
namespace Balanced

theorem row_cost (U : ArrayCode) (i j : Fin 4) :
    (U i j).code.length ≤ (encode U).length :=
  (entry_le Formula.code (U i) j).trans (entry_le (four Formula.code) U i)

private theorem finish_cost (b : ℕ) (p : 1 ≤ b) :
    7*(7*(150*b)+3)+3 ≤ 7500*b := by omega

theorem compose_size : Small encode compose 7500 := by
  intro U W
  let B := (encode U).length + (encode W).length + 1
  have cell (i j) : ((compose U W) i j).code.length ≤ 150 * B := by
    have l := row_cost W i 0
    have a := row_cost W i 1
    have b := row_cost W i 2
    have r := row_cost U 0 j
    have c := row_cost U 1 j
    have d := row_cost U 2 j
    have t : (if j = 3 then W i 3 else nilF).code.length ≤ (encode W).length + 3 := by
      split
      · exact (row_cost _ _ _).trans (Nat.le_add_right _ _)
      · have e : nilF.code.length = 3 := by decide
        omega
    simp only [compose,add,mul,node_size]
    unfold B
    omega
  have each (i) := four_le Formula.code (compose U W i) (cell i)
  have result := four_le (four Formula.code) (compose U W) each
  change (four (four Formula.code) (compose U W)).length ≤ 7500 * B
  exact result.trans (finish_cost B (Nat.succ_pos _))

theorem compose_time : Local encode compose := by
  let s := fun x : ArrayCode × ArrayCode => pairWords (encode x.1) (encode x.2)
  have a : Computes s (fun x => encode x.1) := (Computes.source s).fst
  have b : Computes s (fun x => encode x.2) := (Computes.source s).snd
  apply encode_time.mpr
  intro i j
  have part (l : Fin 4) : Computes s (fun x => (mul (x.2 i l) (x.1 l j)).code) :=
    node_time _ (encode_time.mp b _ _) (encode_time.mp a _ _)
  have last : Computes s (fun x => (if j = 3 then x.2 i 3 else nilF).code) := by
    by_cases e : j = 3
    · simp only [e,ite_true]
      exact encode_time.mp b _ _
    · simp only [ite_eq_right e]
      exact Computes.const _ _
  exact node_time _ (node_time _ (node_time _ (part 0) (part 1)) (part 2)) last

#print axioms compose_size
#print axioms compose_time
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
