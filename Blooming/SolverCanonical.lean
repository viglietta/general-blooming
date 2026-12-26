import SolverSingleTest
import SolverIndexed

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.ETR Signs
open Bridge.Succinct Bridge.TapeSpace Bridge.Workspace
open FreeNet.Physical.Drawing (decodeFile round_trip)

variable (r : ContactPolicy) (s : Bool)

noncomputable def canonical (x : Binary.File) : Atlas r s x :=
  let d := dataSpace r s x
  marked (indexed d.dimension d.formula (slots r s x)) d.formula
    (sceneStart r s x) (sceneGoal r s x)

theorem canonical_ok (x : Binary.File) : Marked r s x (canonical r s x) := by
  exact ⟨indexed_marked (scene_wellformed r s x) (padding_ok r s x) _ _,rfl,rfl⟩

noncomputable def edgeTest : Edge := by
  classical
  exact fun w a b =>
    match decodeFile w with
    | none => false
    | some x =>
      let U := canonical r s x
      let label := resize (slots r s x + 2)
      decide (incident (U (label a)) (U (label b)))

theorem edge_spec (x : Binary.File) (i j : Vertex r s x) :
    edgeTest r s (Binary.code x) i.val j.val = true ↔
      incident (canonical r s x i) (canonical r s x j) := by
  simp [edgeTest,round_trip,resize_ok]

theorem recognizes_edges : Recognizes r s (edgeTest r s) :=
  fun x => ⟨_,canonical_ok r s x,edge_spec r s x⟩

theorem drawing_test (x : Binary.File) :
    (∃ M : Motion (Binary.data x) r, s = true → M.Strict) ↔
      answer (edgeTest r s) (Binary.code x) (port r s x false) (port r s x true) = true := by
  have e := binary_iff r s (Binary.code x)
  simp [compile,← FreeNet.Physical.Drawing.decode_iff,round_trip] at e
  have eq : (fun i j : Vertex r s x =>
      edgeTest r s (Binary.code x) i.val j.val = true) =
      (fun i j => incident (canonical r s x i) (canonical r s x j)) :=
    funext fun i => funext fun j => propext (edge_spec r s x i j)
  rw [answer_ok,eq,← marked_iff r s x (canonical_ok r s x)]
  exact e.symm

def edgeLanguage : Language := fun w => ask (edgeTest r s) w = [true]

theorem membership_of_edge_language (cost : InPSPACE (edgeLanguage r s)) :
    InPSPACE (Affine.onWord r s) := by
  apply single_test r s (edgeTest r s) _ (recognizes_edges r s)
  obtain ⟨f,a,b⟩ := (language_iff _).mp cost
  apply a.change
  intro w
  have h := b w
  simp only [edgeLanguage,ask,List.cons.injEq,and_true] at h
  exact congrArg (fun v => [v]) (Bool.eq_iff_iff.mpr h.symm)

#print axioms canonical_ok
#print axioms drawing_test
#print axioms membership_of_edge_language
end FiniteDrawing.Compile
