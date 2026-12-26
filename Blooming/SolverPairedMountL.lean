import SolverPairedCodes
import SolverPairedHingeRow

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open DividerSpine
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)

theorem mountL_location (k : Row I) :
    Consecutive (Z.baseSheet S (Z.D.mount (.inl k))).outline
      (Z.rowPoint S k (1/2)) (Z.rowPoint S k (-(1/2))) := by
  simp only [Scheme.rowPoint,Chain.joint_lo,Chain.joint_hi]
  exact Z.row_consecutive S k (Z.baseSheet S _).outline

theorem mountL_codes (k : Row I) :
    codes Z S (.inr (.inl k)) =
      ((Z.baseSheet S (Z.D.mount (.inl k))).outline.ordinal
        (Z.supportHead S (Z.D.mount (.inl k))) (mountL_location Z S k).choose,0) := by
  have e : Z.link (.inl (Z.D.mount (.inl k))) (.inr (.inl k)) := rfl
  have t := mountL_location Z S k
  have q := codes_read Z S e t.choose (originAt Z S (.inr (.inl k)))
    (Hinge.mountL Z S k e _ t.choose_spec.1 t.choose_spec.2)
    (Hinge.leafL Z S k e)
  rw [SaddlePolygon.Boundary.Outline.ordinal_base] at q
  exact q

#print axioms mountL_codes
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
