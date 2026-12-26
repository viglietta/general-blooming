import CompileETR
import CompileFile
import ExplicitMotion

namespace FiniteDrawing.Compile
open Occurrence SaddleShell LeanCanny.Connectivity
open FreeNet.Physical.Drawing (decodeFile)

variable (x : Binary.File) (r : ContactPolicy) (s : Bool)

def pointQuery : PointQuery :=
  emitQuery (number x) ((file x).space r s) ((file x).ends false) ((file x).ends true)

theorem dimension_le : (pointQuery x r s).space.dimension ≤ (Binary.code x).length :=
  dimension_bound x

theorem query_ok : (pointQuery x r s).Reachable ↔
    @Occurrence.Affine.query x (storageTopology x) r s := by
  exact (emitQuery_ok _ _ _ _ (lift x (start x)) (lift x (finish x))
    ((file x).ends_iff (file_valid x) false) ((file x).ends_iff (file_valid x) true)).trans
      ((file x).path_iff (file_valid x) r s)

def compile (w : Complexity.Word) : Complexity.Word :=
  match decodeFile w with
  | none => (Input.whole ⟨0,.falsum⟩).encode
  | some f => (Input.point (pointQuery f r s)).encode

theorem compile_ok (w : Complexity.Word) :
    pointLanguage (compile r s w) ↔ Occurrence.Affine.onWord r s w := by
  unfold compile Occurrence.Affine.onWord
  cases h : decodeFile w with
  | none => simp
  | some f => simp [query_ok]

theorem binary_iff (w : Complexity.Word) :
    pointLanguage (compile r s w) ↔ ∃ f, Binary.code f = w ∧
      ∃ M : Motion (Binary.data f) r, s = true → M.Strict :=
  (compile_ok r s w).trans (Occurrence.Affine.onWord_iff _ _ _)

theorem rational_iff (m : ExplicitFile.Mesh) :
    pointLanguage (compile r s (Binary.code (ExplicitFile.make m))) ↔
    ExplicitFile.feasible (ExplicitFile.meshData m) r s :=
  (compile_ok r s _).trans (ExplicitFile.integer_iff m r s)

#print axioms dimension_le
#print axioms query_ok
#print axioms binary_iff
#print axioms rational_iff
end FiniteDrawing.Compile
