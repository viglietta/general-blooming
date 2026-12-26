import CompileShift

namespace FiniteDrawing.Compile.Indexed
open Complexity ConvexUnfolding Occurrence Bridge.GateInit
open Bridge.Emit (ones)
open Serial (two two_poly yes form)

def pinCell (writer : Word → Word) (t : Bool) (k : Axis) (w : Word) :=
  writer (pairWords (coordinate t k w) (index (some t) k w))

def pinAxis (writer : Word → Word) (k : Axis) (w : Word) :=
  two 4 (pinCell writer false k w) (two 4 (pinCell writer true k w) yes)

def pinsRow (writer : Word → Word) (w : Word) :=
  two 4 (pinAxis writer .x w) (two 4 (pinAxis writer .y w) (two 4 (pinAxis writer .z w) yes))

variable {writer : Word → Word}
theorem pinCell_poly (h : PolyTime writer) (t k) : PolyTime (pinCell writer t k) :=
  h.comp (pair_poly (coordinate_poly t k) (index_poly (some t) k))

theorem pinAxis_poly (h : PolyTime writer) (k) : PolyTime (pinAxis writer k) :=
  two_poly 4 (pinCell_poly h false k) (two_poly 4 (pinCell_poly h true k) (const_poly _))

theorem pinsRow_poly (h : PolyTime writer) : PolyTime (pinsRow writer) :=
  two_poly 4 (pinAxis_poly h .x)
    (two_poly 4 (pinAxis_poly h .y) (two_poly 4 (pinAxis_poly h .z) (const_poly _)))

theorem pinsRow_ok
    (ok : ∀ (x : Binary.File) (d : Face x) (j : Slot x d) (t : Bool) (k : Axis),
      writer (pairWords (expr x d j t k).code (ones ((number x) (Serial.link x (some t) d j k)).val)) =
        form (number x) (pinTest (expr x d j t k) (fixedWire x d j k t)))
    (x : Binary.File) (d : Face x) (j : Slot x d) :
    pinsRow writer (loc x d j) = form (number x) (Serial.pinPart x d j) := by
  have cell (t k) : pinCell writer t k (loc x d j) =
      form (number x) (pinTest (expr x d j t k) (fixedWire x d j k t)) := by
    rw [pinCell,index_ok,loc,coordinate_ok,ok]
  have finish : yes = form (number x) trueF := rfl
  simp only [pinsRow,pinAxis,cell,finish,Serial.both]
  rfl

#print axioms pinsRow_poly
#print axioms pinsRow_ok
end FiniteDrawing.Compile.Indexed
