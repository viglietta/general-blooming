import SolverSampleShellFlip

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

def line (I : Side) (P : Point) := excess I.a I.b I.h P.1 P.2.1

def cosine (I H : Side) := I.a*H.a + I.b*H.b

theorem cosine_comm (I H : Side) : cosine I H = cosine H I := by
  unfold cosine
  ring

theorem cosine_le (I H : Side) : cosine I H ≤ 1 := by
  unfold cosine
  nlinarith [I.unit,H.unit,sq_nonneg (I.a-H.a),sq_nonneg (I.b-H.b)]

theorem coords_le (P Q : Point) :
    |P.1-Q.1| ≤ dist P Q ∧ |P.2.1-Q.2.1| ≤ dist P Q ∧ |P.2.2-Q.2.2| ≤ dist P Q := by
  simp only [Prod.dist_eq,Real.dist_eq]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem depth_le (P Q : Point) : P.2.2-Q.2.2 ≤ dist P Q :=
  (le_abs_self _).trans (coords_le P Q).2.2

theorem line_le (I : Side) (P Q : Point) :
    line I P - line I Q ≤ 2 * dist P Q := by
  obtain ⟨x,y,_⟩ := coords_le P Q
  have a : |I.a| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [I.unit,sq_nonneg I.b]
  have b : |I.b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [I.unit,sq_nonneg I.a]
  have r := (mul_le_mul a x (abs_nonneg _) zero_le_one)
  have s := (mul_le_mul b y (abs_nonneg _) zero_le_one)
  rw [← abs_mul,one_mul] at r s
  unfold line excess
  linarith only [(abs_le.mp r).2,(abs_le.mp s).2]

theorem line_push (H I : Side) (P : Point) (t τ : ℝ) :
    line H (pose I t τ P) = line H P + P.2.2 * gain I.shift t τ * cosine H I :=
  excess_push _ _ _ _ _ _ _ _ _

theorem RimAt.own (m : RimAt L i P) :
    line (L i) P = (L i).shift * P.2.2 := by
  have h : (L i).slack P.1 P.2.1 P.2.2 = 0 := m.2
  unfold line excess
  unfold Side.slack at h
  linarith only [h]

theorem other (m : P ∈ cell L) (i : ι) :
    line (L i) P ≤ (L i).shift * P.2.2 := by
  have h : 0 ≤ (L i).slack P.1 P.2.1 P.2.2 := m.2 i
  unfold line excess
  unfold Side.slack at h
  linarith only [h]

theorem RimAt.gain_line (m : RimAt L i P) (t τ : ℝ) :
    line (L i) (pose (L i) t τ P) =
      P.2.2 * ((L i).shift + gain (L i).shift t τ) := by
  have h : cosine (L i) (L i) = 1 := by unfold cosine; linarith only [(L i).unit]
  rw [line_push,m.own,h]
  ring

@[simp] theorem dist_cross (b : Bool) (t : ℝ) (P Q : Point) :
    dist (cross b t P) (cross b t Q) = dist P Q := by
  cases b
  · rfl
  simp only [Prod.dist_eq,Real.dist_eq,cross,ite_true]
  rw [show t-P.2.2-(t-Q.2.2) = -(P.2.2-Q.2.2) by ring,abs_neg]

#print axioms dist_cross
#print axioms line_le
#print axioms RimAt.gain_line
end TriangleTree.Book.Jacket
