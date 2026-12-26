import AssemblyStatic
import ClosedConclusion

namespace FreeNet.Program
open Bridge Complexity SaddleShell

theorem closed_complete (r : ContactPolicy) :
    TapeSpace.InPSPACE (geometricTable r) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (geometricTable r) :=
  geometric_complete realized r

theorem closed_decision :
    ∃ M : Machine, TapeSpace.PolynomialSpaceMachine M ∧
      (∀ r : ContactPolicy, ∀ w, Accepts M w ↔ geometricTable r w) ∧
      ∀ i : NCLWord.Input, ∀ Z : Build i.2, ∀ r : ContactPolicy,
        (Accepts M (Source.Wire.wiring i.2) ↔ Nonempty (Bloom Z.W r)) :=
  geometric_decision realized

theorem closed_reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => Source.Wire.wiring (i w).2) ∧
      ∀ w, let Z := construct (i w).2
           Z.ClosedGeometry ∧ ∀ r : ContactPolicy,
             (A w ↔ Nonempty (Bloom Z.W r)) ∧
             (geometricTable r (Source.Wire.wiring (i w).2) ↔ Nonempty (Bloom Z.W r)) := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  refine ⟨i, Source.Wire.output_poly (i:=i) time,fun w => ?_⟩
  intro Z
  exact ⟨Z.geometry,fun r => ⟨(ok w).trans (Z.bloom_iff r).symm,exact_input Z r⟩⟩

theorem single_answer {m n : ℕ} {I : SingleCut.Instance n} {J : SingleCut.Instance m}
    (h : Source.Wire.wiring I = Source.Wire.wiring J)
    (Z : Build I) (Y : Build J) (r s : ContactPolicy) :
    Nonempty (Bloom Z.W r) ↔ Nonempty (Bloom Y.W s) :=
  (Z.bloom_iff r).trans ((Source.Wire.wiring_congr I J h).trans (Y.bloom_iff s).symm)

#print axioms closed_complete
#print axioms closed_decision
#print axioms closed_reduction
#print axioms single_answer

end FreeNet.Program
