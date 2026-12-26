import SolverWingHandles
import SolverFanJointExtract

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Book.Attach Balance.Zigzag
open FreeNet.Distributed.Twelve.Lever (ratio lower pivotL pivotR)
open SaddleKin (Side coords V)
namespace Strip
variable {n : ℕ} {r : ℝ}

def hinge (d : Side) (r a b : ℝ) := drive d r a b (2*0*0) 1

theorem along (d : Side) (r a b y : ℝ) :
    coords (d.hinge (1/r^3) (r^10) b a y) =
      Blade.Joint.line (hinge d r a b).d (hinge d r a b).o (y * ratio r a) := by
  have e : ratio r a ≠ 0 := (zero_lt_one.trans_le (lower r a)).ne'
  unfold Blade.Joint.line
  apply congrArg coords
  cases d <;> ext <;>
    simp only [hinge,drive,pivotL,pivotR,SaddleKin.add,SaddleKin.sm,
      Side.hinge,SaddleKin.leftH,SaddleKin.rightH,SaddleKin.line] <;>
    field_simp <;> ring

variable (C : Balance.Chain n) (d : Side)

theorem chord (h : 0 < r) (j : Cut n) :
    let a := supportAxis C d r j
    ∃ x y : ℝ, x ≠ y ∧
      coords (vertex C d r (start j)) = Blade.Joint.line a.d a.o x ∧
      coords (vertex C d r (stop j)) = Blade.Joint.line a.d a.o y := by
  obtain ⟨l,m,u⟩ := order j
  have xy := diagonal C d h (l.trans m) u
  let a := C.chordSlope (start j) (stop j) / Book.Attach.reach r
  let b := C.intercept (start j) (stop j)
  have h1 := Book.Attach.strict C d h (l.trans m) u
  simp only [vertex,transverse] at h1
  have h2 := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans_le (lower r a))
  refine ⟨_,_,h2.ne',?_,?_⟩
  · exact (congrArg coords xy.1).trans (along d r a b _)
  exact (congrArg coords xy.2).trans (along d r a b _)

#print axioms chord
end Strip
end TriangleTree.Crossing
