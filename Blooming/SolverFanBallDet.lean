import SolverFanBallSkin

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
def det (A B C : Point) : ℝ :=
  (B.1-A.1)*(C.2.1-A.2.1) - (B.2.1-A.2.1)*(C.1-A.1)

def test (L P : Point) : ℝ := L.1*P.1+L.2.1*P.2.1+L.2.2

theorem add_test (L R P : Point) : test (L+R) P = test L P + test R P := by
  change (L.1+R.1)*P.1+(L.2.1+R.2.1)*P.2.1+(L.2.2+R.2.2) = _
  unfold test
  ring

theorem cycle (A B C : Point) : det A B C = det B C A := by
  unfold det
  ring

theorem swap (A B C : Point) : det B A C = -det A B C := by
  unfold det
  ring

theorem trace_test (L A B C P : Point) :
    det A B C * test L P =
      det A B P * test L C + det B C P * test L A + det C A P * test L B := by
  unfold test det
  ring

theorem trace (A B C P : Point) :
    det A B C = det B C P + det C A P + det A B P := by
  unfold det
  ring

theorem one_side {L A B C P : Point} {s : ℝ}
    (a : test L A = 0) (b : test L B = 0) (c : 0 < test L C)
    (p : 0 ≤ test L P) (e : 0 ≤ s * det A B C) : 0 ≤ s * det A B P := by
  apply nonneg_of_mul_nonneg_left _ c
  have h := trace_test L A B C P
  rw [a,b,mul_zero,mul_zero,add_zero,add_zero] at h
  rw [mul_assoc,← h,← mul_assoc]
  exact mul_nonneg e p

private theorem expand (L R U A B C : Point) :
    det A B C * (L.1*(R.2.1*U.2.2-R.2.2*U.2.1) +
      L.2.1*(R.2.2*U.1-R.1*U.2.2) + L.2.2*(R.1*U.2.1-R.2.1*U.1)) =
      test L A*(test R B*test U C-test R C*test U B) +
      test L B*(test R C*test U A-test R A*test U C) +
      test L C*(test R A*test U B-test R B*test U A) := by
  unfold test det
  ring

theorem nonzero {L R U A B C : Point} (a : test L A = 0) (b : test R B = 0)
    (c : test U C = 0) (ab : 0 < test L B) (ac : 0 < test L C)
    (ba : 0 < test R A) (bc : 0 < test R C) (ca : 0 < test U A)
    (cb : 0 < test U B) : det A B C ≠ 0 := by
  intro e
  have h := expand L R U A B C
  rw [e,a,b,c] at h
  simp only [zero_mul,mul_zero,sub_zero,zero_add] at h
  exact (ne_of_lt (add_pos (mul_pos ab (mul_pos bc ca)) (mul_pos ac (mul_pos ba cb)))) h

#print axioms nonzero
end Fill
end TriangleTree.Book.Jacket
