import SolverGuard
import SolverEndpoint
import CompileReduction

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.Connectivity
open Bridge.Succinct Bridge.TapeSpace
open Bridge.SourceSpace (Bits)

variable (r : ContactPolicy) (s : Bool)
abbrev Scene (x : Binary.File) := Fin (pointQuery x r s).space.dimension → ℝ

noncomputable def sceneStart (x : Binary.File) : Scene r s x :=
  lift x (start x) ∘ (number x).symm
noncomputable def sceneGoal (x : Binary.File) : Scene r s x :=
  lift x (finish x) ∘ (number x).symm
def scene (x : Binary.File) : Set (Scene r s x) := (pointQuery x r s).space.realization

theorem scene_wellformed (x : Binary.File) : (pointQuery x r s).space.WellFormed :=
  emitFormula_arity (number x) ((file x).space r s)

theorem scene_endpoints (x : Binary.File) :
    Denotes (pointQuery x r s).space.dimension (pointQuery x r s).source (sceneStart r s x) ∧
    Denotes (pointQuery x r s).space.dimension (pointQuery x r s).target (sceneGoal r s x) :=
  ⟨emitDenotes (number x) _ _ ((file x).ends_iff (file_valid x) false),
    emitDenotes (number x) _ _ ((file x).ends_iff (file_valid x) true)⟩

theorem scene_iff (x : Binary.File) :
    (pointQuery x r s).Reachable ↔ JoinedIn (scene r s x) (sceneStart r s x) (sceneGoal r s x) :=
  (PointQuery.reachable_iff (q:=pointQuery x r s)
    (scene_endpoints r s x).1 (scene_endpoints r s x).2).trans
    (and_iff_right (scene_wellformed r s x))

theorem membership_of_regions (L : Labels Binary.File)
    (U : ∀ x, Bits (L.width x) → Set (Scene r s x))
    (cost : L.Effective Binary.code)
    (geo : L.Realizes (scene r s) (sceneStart r s) (sceneGoal r s) U) :
    InPSPACE (Affine.onWord r s) := by
  classical
  obtain ⟨f,a,b⟩ := L.joined_space _ _ _ U cost geo
  apply (valid_files_iff r s).mpr
  apply a.change
  intro x
  simp only [pointAnswer,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,scene_iff,b]

#print axioms scene_endpoints
#print axioms scene_iff
#print axioms membership_of_regions
end FiniteDrawing.Compile
