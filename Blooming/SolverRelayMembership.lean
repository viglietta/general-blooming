import SolverRelayDrawing
import SolverTriangularJetLaws
import SolverContactRadiusJointLaws

namespace FiniteDrawing.FiniteZero.ContactRadius
open Complexity Bridge.Workspace LeanCanny.ETR LeanCanny.Connectivity Set
open Bridge.Emit (ones)
open scoped Classical
noncomputable section

theorem compact_connectivity : CompactPath :=
  Relay.compact_path Triangular.LocalAxis.jetLaws Relay.jointLaws

theorem paths {X : Type} {s : X → Word} {n : X → ℕ} {f a b : X → Formula}
    {u v : ∀ x, Fin (n x) → ℝ}
    (hn : Space s (fun x => ones (n x))) (hf : Space s (fun x => (f x).toData.toBits))
    (ha : Space s (fun x => (a x).toData.toBits)) (hb : Space s (fun x => (b x).toData.toBits))
    (arity : ∀ x, (f x).arity ≤ n x)
    (src : ∀ x, Denotes (n x) (a x) (u x)) (tgt : ∀ x, Denotes (n x) (b x) (v x)) :
    Space s (fun x => [decide (JoinedIn (Signs.accepted (n x) (f x)) (u x) (v x))]) :=
  Form.decide_path (n:=n) (f:=f) (a:=a) (b:=b) (u:=u) (v:=v)
    compact_connectivity hn hf ha hb arity src tgt

#print axioms compact_connectivity
#print axioms paths
end
end FiniteDrawing.FiniteZero.ContactRadius

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell Bridge.TapeSpace

theorem drawing_membership (r : ContactPolicy) (s : Bool) :
    InPSPACE (Affine.onWord r s) :=
  membership_from_compact FiniteZero.ContactRadius.compact_connectivity r s

theorem occurrence_membership (r : ContactPolicy) (s : Bool) :
    InPSPACE (Occurrence.onWord r s) := by
  rw [show Occurrence.onWord r s = Affine.onWord r s from
    funext fun w => propext (Affine.onWord_eq r s w).symm]
  exact drawing_membership r s

theorem binary_membership (r : ContactPolicy) : InPSPACE (Binary.language r) := by
  rw [show Binary.language r = Affine.onWord r false from
    funext fun w => propext (Affine.ordinary_iff r w).symm]
  exact drawing_membership r false

#print axioms drawing_membership
#print axioms occurrence_membership
#print axioms binary_membership
end FiniteDrawing.Compile
