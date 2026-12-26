import SolverDiagram
import SolverPadding

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell LeanCanny.Connectivity Signs
open Bridge.Succinct Bridge.SourceSpace

variable (r : ContactPolicy) (s : Bool)

abbrev sceneBudget (x : Binary.File) :=
  Signs.budget (dataSpace r s x).dimension (dataSpace r s x).formula

def SceneGraph (x : Binary.File) {w : ℕ} (U : Bits w → Set (Scene r s x)) :=
  Pieces (dataSpace r s x).dimension (dataSpace r s x).formula U
    (fun i j => incident (U i) (U j))

theorem graph_exists (x : Binary.File) {w : ℕ} (h : sceneBudget r s x ≤ w) :
    ∃ U : Bits w → Set (Scene r s x), SceneGraph r s x U := by
  obtain ⟨U,p,_⟩ := diagram (scene_wellformed r s x) w h
  exact ⟨U,p⟩

theorem exact_graph (x : Binary.File) {w : ℕ} {U : Bits w → Set (Scene r s x)}
    (G : SceneGraph r s x U) :
    (∃ M : Motion (Binary.data x) r, s = true → M.Strict) ↔
      ∃ i j, sceneStart r s x ∈ U i ∧ sceneGoal r s x ∈ U j ∧
        SingleCut.Reach (fun a b => incident (U a) (U b)) i j := by
  let : Finite (Bits w) := Finite.of_equiv _ (wordEquiv w)
  have q : (∃ M : Motion (Binary.data x) r, s = true → M.Strict) ↔
      (pointQuery x r s).Reachable := by
    have eq := binary_iff r s (Binary.code x)
    simp [compile,← FreeNet.Physical.Drawing.decode_iff,
      FreeNet.Physical.Drawing.round_trip] at eq
    exact eq.symm
  exact q.trans ((scene_iff r s x).trans
    (Pieces.path_iff G (scene_wellformed r s x) (FiniteZero.local_finite _ _) _ _))

theorem short_graph :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File,
      ∃ U : Bits (b (Binary.code x).length) → Set (Scene r s x), SceneGraph r s x U := by
  obtain ⟨b,p,h⟩ := width_poly r s
  exact ⟨b,p,fun x => graph_exists r s x (h x)⟩

theorem padded_graph (x : Binary.File) :
    ∃ U : Bits (padding r s (Binary.code x)) → Set (Scene r s x), SceneGraph r s x U :=
  graph_exists r s x (padding_ok r s x)

#print axioms graph_exists
#print axioms exact_graph
#print axioms short_graph
#print axioms padded_graph
end FiniteDrawing.Compile
