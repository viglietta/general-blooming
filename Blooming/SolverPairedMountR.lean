import SolverPairedCodes
import SolverPairedHingeCol

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open DividerSpine
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)

theorem mountR_location (k : Col I) :
    Consecutive (Z.baseSheet S (Z.D.mount (.inr k))).outline
      (Z.colPoint S k (-(1/2))) (Z.colPoint S k (1/2)) := by
  simp only [Scheme.colPoint,Chain.joint_lo,Chain.joint_hi]
  exact Z.col_consecutive S k (Z.baseSheet S _).outline

theorem mountR_codes (k : Col I) :
    codes Z S (.inr (.inr k)) =
      ((Z.baseSheet S (Z.D.mount (.inr k))).outline.ordinal
        (Z.supportHead S (Z.D.mount (.inr k))) (mountR_location Z S k).choose,0) := by
  have e : Z.link (.inl (Z.D.mount (.inr k))) (.inr (.inr k)) := rfl
  have t := mountR_location Z S k
  have q := codes_read Z S e t.choose (originAt Z S (.inr (.inr k)))
    (Hinge.mountR Z S k e _ t.choose_spec.1 t.choose_spec.2)
    (Hinge.leafR Z S k e)
  rw [SaddlePolygon.Boundary.Outline.ordinal_base] at q
  exact q

#print axioms mountR_codes
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
