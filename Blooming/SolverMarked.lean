import SolverScene
import SolverAnchors

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.Connectivity Signs
open Bridge.Succinct Bridge.SourceSpace SingleCut Set

variable (r : ContactPolicy) (s : Bool)
abbrev slots (x : Binary.File) := padding r s (Binary.code x)
abbrev Vertex (x : Binary.File) := Bits (slots r s x + 2)
abbrev Atlas (x : Binary.File) := Vertex r s x → Set (Scene r s x)
abbrev port (x : Binary.File) (b : Bool) : Vertex r s x := mark (slots r s x) b

structure Marked (x : Binary.File) (U : Atlas r s x) : Prop where
  graph : SceneGraph r s x U
  left : U (port r s x false) = anchor (dataSpace r s x).dimension
    (dataSpace r s x).formula (sceneStart r s x)
  right : U (port r s x true) = anchor (dataSpace r s x).dimension
    (dataSpace r s x).formula (sceneGoal r s x)

theorem marked_exists (x : Binary.File) : ∃ U : Atlas r s x, Marked r s x U := by
  obtain ⟨U,h⟩ := padded_graph r s x
  obtain ⟨V,p,a,b⟩ := add_marks h (sceneStart r s x) (sceneGoal r s x)
  exact ⟨V,p,a,b⟩

theorem live_ends {X I : Type} [TopologicalSpace X] {U : I → Set X} {i j : I}
    (p : Reach (fun a b => incident (U a) (U b)) i j) (ne : i ≠ j) :
    (U i).Nonempty ∧ (U j).Nonempty := by
  induction p with
  | refl => exact (ne rfl).elim
  | @step a b c e _ ih =>
    have pair := live_contact e
    by_cases h : b = c
    · exact h ▸ pair
    · exact ⟨pair.1,(ih h).2⟩

theorem marked_iff (x : Binary.File) {U : Atlas r s x} (H : Marked r s x U) :
    (pointQuery x r s).Reachable ↔
      Reach (fun i j => incident (U i) (U j)) (port r s x false) (port r s x true) := by
  let : Finite (Vertex r s x) := Finite.of_equiv _ (wordEquiv _)
  have hf := scene_wellformed r s x
  have C := Pieces.cover H.graph hf (FiniteZero.local_finite _ _)
  rw [scene_iff]
  constructor
  · intro p
    apply (C.joined_iff_at _ _).mp p
    · rw [H.left]
      exact ⟨p.source_mem,self_mem hf _⟩
    · rw [H.right]
      exact ⟨p.target_mem,self_mem hf _⟩
  · intro q
    obtain ⟨a,b⟩ := live_ends q (mark_ne _)
    rw [H.left] at a
    rw [H.right] at b
    obtain ⟨_,ha,_⟩ := a
    obtain ⟨_,hb,_⟩ := b
    exact C.joined_of_reach q _ (H.left.symm ▸ ⟨ha,self_mem hf _⟩)
      _ (H.right.symm ▸ ⟨hb,self_mem hf _⟩)

#print axioms marked_exists
#print axioms marked_iff
end FiniteDrawing.Compile
