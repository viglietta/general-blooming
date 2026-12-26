import ClearBinary
namespace PairedInteger
open Complexity ConvexUnfolding ExplicitFile

def qcode (q : ℚ) := pairWords [decide (q.num < 0)] (pairWords (digits q.num.natAbs) (digits q.den))
def vcode (v : Triple) := pairWords (qcode v.1) (pairWords (qcode v.2.1) (qcode v.2.2))
def ecode (e : Entry) := pairWords (vcode e.1) (vcode e.2)
def rows := FiniteDrawing.Binary.pack ecode
def mesh := FiniteDrawing.Binary.pack rows
end PairedInteger
