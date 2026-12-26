import SolverContactRadiusDecide
import SolverReadFile
import SolverMotion

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.Connectivity
open Bridge.TapeSpace
open FiniteZero.ContactRadius

theorem membership_from_compact (solve : CompactPath) (r : ContactPolicy) (s : Bool) :
    InPSPACE (Affine.onWord r s) := by
  classical
  apply (valid_files_iff r s).mpr
  have run := Form.decide_path (u:=sceneStart r s) (v:=sceneGoal r s) solve
    (fileDimension_space r s) (fileFormula_space r s)
    (fileSource_space r s) (fileTarget_space r s)
    (scene_wellformed r s) (fun x => (scene_endpoints r s x).1)
    (fun x => (scene_endpoints r s x).2)
  apply run.change
  intro x
  simp only [pointAnswer,List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,scene_iff]
  rfl

#print axioms membership_from_compact
end FiniteDrawing.Compile
