import SolverBookSlope
import SolverBookLift

noncomputable section
namespace TriangleTree.Balance.Chain
set_option maxHeartbeats 300000
variable {n i j k : ℕ} (C : Chain n)

theorem time_pos (t : j ≤ n) : 0 < C.time j := one_div_pos.mpr (C.pos t)

theorem successive (a : i < j) (b : j < k) (t : k ≤ n) :
    C.chordSlope i j < C.chordSlope j k := by
  have lo := (C.intercept_bounds a (b.le.trans t)).2
  have hi := (C.intercept_bounds b t).1
  have u := C.ordered (j-1) j (by omega) (b.trans_le t)
  apply lt_of_mul_lt_mul_right _ (C.time_pos (b.le.trans t)).le
  linarith only [lo,hi,u,(C.chord a (b.le.trans t)).2,(C.chord b t).1]

def area (i j k : ℕ) :=
  (C.time j-C.time i)*(C.place k-C.place j) - (C.place j-C.place i)*(C.time k-C.time j)

theorem area_neg (a : i < j) (b : j < k) (t : k ≤ n) : C.area i j k < 0 := by
  obtain ⟨h₁,h₂⟩ := C.chord a (b.le.trans t)
  obtain ⟨h₃,h₄⟩ := C.chord b t
  have d : C.place j-C.place i = -C.chordSlope i j * (C.time j-C.time i) := by
    linarith only [h₁,h₂]
  have e : C.place k-C.place j = -C.chordSlope j k * (C.time k-C.time j) := by
    linarith only [h₃,h₄]
  have f := mul_neg_of_neg_of_pos (sub_neg.mpr (C.successive a b t))
    (mul_pos (sub_pos.mpr (C.increasing a (b.le.trans t))) (sub_pos.mpr (C.increasing b t)))
  rw [area,e,d]
  convert f using 1
  ring

#print axioms area_neg
end TriangleTree.Balance.Chain
