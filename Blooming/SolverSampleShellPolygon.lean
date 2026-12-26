import SolverSampleShellTransmit

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

abbrev XY := ℝ × ℝ

def turn2 (A B C : XY) := (B.1-A.1)*(C.2-A.2) - (B.2-A.2)*(C.1-A.1)

structure Polygon (n : ℕ) where
  p : Fin (n+1) → XY
  clockwise : Bool
  separate : ∀ i : Fin (n+1), i-1 ≠ i+1
  next : ∀ i : Fin (n+1), i ≠ i+1
  strict : ∀ i j, j ≠ i → j ≠ i+1 →
    0 < sign clockwise * turn2 (p i) (p (i+1)) (p j)

namespace Polygon
variable {n : ℕ} (A : Polygon n) (i : Fin (n+1))

def x := (A.p (i+1)).1 - (A.p i).1
def y := (A.p (i+1)).2 - (A.p i).2
def len := Real.sqrt (A.x i ^ 2 + A.y i ^ 2)

theorem bend :
    0 < sign A.clockwise * (A.x (i-1)*A.y i - A.y (i-1)*A.x i) := by
  have h := A.strict i (i-1)
    (fun z => A.next i ((sub_add_cancel i 1).symm.trans (congrArg (·+1) z))) (A.separate i)
  simp only [x,y,sub_add_cancel]
  unfold turn2 at h
  linarith only [h]

theorem positive : 0 < A.len i := by
  rw [len,Real.sqrt_pos]
  by_contra! v
  have r : A.x i = 0 := by nlinarith [sq_nonneg (A.y i)]
  have s : A.y i = 0 := by nlinarith [sq_nonneg (A.x i)]
  have g := A.bend i
  rw [r,s] at g
  simp at g

def normal (s : ℝ) : Side where
  a := sign A.clockwise * A.y i / A.len i
  b := -sign A.clockwise * A.x i / A.len i
  h := sign A.clockwise * A.y i / A.len i * (A.p i).1 +
    -sign A.clockwise * A.x i / A.len i * (A.p i).2
  shift := s
  unit := by
    have r : sign A.clockwise ^ 2 = 1 := by rw [sq,sign_sq]
    rw [div_pow,div_pow,mul_pow,mul_pow,neg_sq,r,← add_div,one_mul,one_mul,
      add_comm (A.y i ^ 2)]
    have h := pow_ne_zero 2 (A.positive i).ne'
    have e : A.len i ^ 2 = A.x i ^ 2 + A.y i ^ 2 := Real.sq_sqrt (by positivity)
    rw [← e,div_self h]

theorem slack (j : Fin (n+1)) (s : ℝ) :
    (A.normal i s).slack (A.p j).1 (A.p j).2 0 * A.len i =
      sign A.clockwise * turn2 (A.p i) (A.p (i+1)) (A.p j) := by
  have h := (A.positive i).ne'
  simp only [Side.slack,normal,zero_mul,add_zero,sub_mul,add_mul,
    mul_right_comm (_ / A.len i) _ (A.len i),div_mul_cancel₀ _ h]
  unfold x y turn2
  ring

#print axioms normal
#print axioms slack
end Polygon
end TriangleTree.Book.Jacket
