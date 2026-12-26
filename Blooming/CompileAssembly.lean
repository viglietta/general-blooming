import CompileDriver
import CompilePinRow
import CompileWriterProof

namespace FiniteDrawing.Compile.Indexed
open Complexity SaddleShell Occurrence Bridge.TapeSpace
open ConvexUnfolding.SectionE.RegisteredPairMaps
open Bridge.Emit (ones)

theorem fixed_ok (x : Binary.File) (d : Face x) (j : Slot x d) (t : Bool) (k : Axis) :
    Walk.writer (pairWords (expr x d j t k).code (ones ((number x) (Serial.link x (some t) d j k)).val)) =
      Serial.form (number x) (pinTest (expr x d j t k) (fixedWire x d j k t)) :=
  Walk.writer_ok _ _ _ _ (shift_ok x d j t k)

theorem pin_ok (x : Binary.File) (d : Face x) (j : Slot x d) :
    pinsRow Walk.writer (loc x d j) = Serial.form (number x) (Serial.pinPart x d j) :=
  pinsRow_ok fixed_ok x d j

variable (A : Pairs) {r : ContactPolicy} (s : Bool)
theorem compile_of_pairs (h : A.Fast) (v : A.Correct r) : PolyTime (compile r s) :=
  A.machine s h v (pinsRow_poly Walk.writer_poly) pin_ok

theorem membership_of_pairs (h : A.Fast) (v : A.Correct r)
    (solver : InPSPACE LeanCanny.Connectivity.pointLanguage) :
    InPSPACE (Affine.onWord r s) :=
  membership_of_machines r s solver (compile_of_pairs A s h v)

#print axioms pin_ok
#print axioms compile_of_pairs
#print axioms membership_of_pairs
end FiniteDrawing.Compile.Indexed
