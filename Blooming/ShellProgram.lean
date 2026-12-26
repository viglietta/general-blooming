import RootMotion
import ShellNet
import DiskTable

noncomputable section
namespace FreeNet.Program
open SaddleShell Set Source.Marked Complexity Bridge

variable {n : ℕ} (I : SingleCut.Instance n)

structure Build where
  H : Ports (Pin (Edges I) (Gates I))
  μ : ℝ
  F : Family H μ
  C : Cuts F
  fit : Fitted (net I) (selector I) (start I) C
  attachment : Attach C

namespace Build

variable {I} (Z : Build I)
def W := Z.fit.dock Z.attachment
def strong := Nonempty (Motion Z.W)
def relaxed :=
  ∃ M : FrontMotion Z.W, Apart (net I) (selector I) (start I) Z.C M.move

theorem strict : StrictDrawing Z.C Z.W.draw :=
  strict_drawing Z.W Z.fit.flat_safe

theorem ball :
    ∃ b : Metric.closedBall center3 (1/2) ≃ₜ Z.F.solid,
    ∃ s : Metric.sphere center3 (1/2) ≃ₜ Z.F.skin,
      ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point) :=
  Z.F.geometric_ball

theorem yes : Z.strong ↔ I.canReverse :=
  (Z.fit.closed_iff Z.attachment (gates I) (protected_or_net I) (initial I)).trans (reach_iff I)

theorem necessary : Z.relaxed ↔ I.canReverse :=
  (Z.fit.weak_iff Z.attachment (gates I) (protected_or_net I) (initial I)).trans (reach_iff I)

theorem intermediate (P : Prop) (lo : Z.strong → P) (hi : P → Z.relaxed) :
    P ↔ I.canReverse :=
  ⟨fun h => Z.necessary.mp (hi h),fun h => lo (Z.yes.mpr h)⟩

end Build

def StaticExistence := ∀ i : NCLWord.Input, Nonempty (Build i.2)

def shellTable : Language := Source.Wire.recorded (fun i => ∃ Z : Build i.2, Z.strong)

theorem if_static (build : StaticExistence) :
    TapeSpace.InPSPACE shellTable ∧
      ∀ A, TapeSpace.InPSPACE A → PolyRed A shellTable := by
  apply Source.Table.complete
  intro i
  exact ⟨fun ⟨Z,hZ⟩ => Z.yes.mp hZ,fun h => (build i).elim fun Z => ⟨Z,Z.yes.mpr h⟩⟩

theorem decide_built :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
    ∀ i : NCLWord.Input, ∀ Z : Build i.2,
    (Accepts M (Source.Wire.wiring i.2) ↔ Z.strong) ∧
    (Accepts M (Source.Wire.wiring i.2) ↔ Z.relaxed) := by
  obtain ⟨M,h,ok⟩ := (table_complete .weak).1
  refine ⟨M,h,fun i Z => ?_⟩
  rw [← ok,exact_table,spec,Z.yes,Z.necessary]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms FreeNet.Program.Build.strict
#print axioms FreeNet.Program.Build.ball
#print axioms FreeNet.Program.Build.yes
#print axioms FreeNet.Program.Build.necessary
#print axioms FreeNet.Program.if_static
#print axioms FreeNet.Program.decide_built
end FreeNet.Program
