import SolverPieces
import SolverMotion
import SolverSize

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.Connectivity Signs
open Bridge.Succinct Bridge.TapeSpace
open Bridge.SourceSpace (Bits)

variable (r : ContactPolicy) (s : Bool)
abbrev dataSpace (x : Binary.File) := (pointQuery x r s).space

structure AlgebraicSearch (L : Labels Binary.File)
    (U : ∀ x, Bits (L.width x) → Set (Scene r s x)) : Prop where
  effective : L.Effective Binary.code
  boxes : ∀ x, LocalFinite (dataSpace r s x).dimension (dataSpace r s x).formula
  pieces : ∀ x, Pieces (dataSpace r s x).dimension (dataSpace r s x).formula (U x)
    (fun i j => L.edge (L.context x) i.val j.val = true)
  start : ∀ x (i : Bits (L.width x)), L.accept false x i.val = true ↔ sceneStart r s x ∈ U x i
  goal : ∀ x (i : Bits (L.width x)), L.accept true x i.val = true ↔ sceneGoal r s x ∈ U x i

theorem membership_of_frontier (L : Labels Binary.File)
    (U : ∀ x, Bits (L.width x) → Set (Scene r s x)) (h : AlgebraicSearch r s L U) :
    InPSPACE (Affine.onWord r s) :=
  membership_of_regions r s L U h.effective
    ⟨fun x => (h.pieces x).cover (scene_wellformed r s x) (h.boxes x),h.start,h.goal⟩

#print axioms membership_of_frontier
end FiniteDrawing.Compile
