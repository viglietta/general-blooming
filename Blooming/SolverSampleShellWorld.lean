import SolverSampleShellWedge
import ShellCreaseBasis

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {E G : Placement} {J : Side}

theorem sq_lower (P Q : Point) : dist P Q ^ 2 ≤ sqDist P Q := by
  simp only [Prod.dist_eq,Real.dist_eq,sqDist]
  have a := sq_nonneg (P.1 - Q.1)
  have c := sq_nonneg (P.2.1 - Q.2.1)
  have d := sq_nonneg (P.2.2 - Q.2.2)
  rcases le_total |P.1-Q.1| (max |P.2.1-Q.2.1| |P.2.2-Q.2.2|) with r|r
  · rw [max_eq_right r]
    rcases le_total |P.2.1-Q.2.1| |P.2.2-Q.2.2| with x|x
    · rw [max_eq_right x,sq_abs]; linarith
    rw [max_eq_left x,sq_abs]; linarith
  rw [max_eq_left r,sq_abs]; linarith

theorem sq_upper (P Q : Point) : sqDist P Q ≤ (2*dist P Q)^2 := by
  obtain ⟨a,c,d⟩ := coords_le P Q
  have aux {x : ℝ} (w : |x| ≤ dist P Q) : x^2 ≤ (dist P Q)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) w _
  unfold sqDist
  linarith only [aux a,aux c,aux d,sq_nonneg (dist P Q)]

theorem closer (E : Placement) (P Q : Point) :
    dist P Q ≤ 2 * dist (E.f P) (E.f Q) := by
  have z := sq_upper (E.f P) (E.f Q)
  rw [E.rigid] at z
  nlinarith only [z,sq_lower P Q,show 0 ≤ dist (E.f P) (E.f Q) from dist_nonneg]

theorem gate_lip (H : Side) (w : 0 < t) (P Q : Point) :
    gate H t P - gate H t Q ≤ (|H.shift|+2*t)*dist P Q := by
  have z := mul_le_mul_of_nonneg_left (coords_le P Q).2.2 (abs_nonneg H.shift)
  rw [← abs_mul] at z
  have h := line_le H Q P
  rw [dist_comm] at h
  unfold gate
  linarith only [(abs_le.mp z).2,mul_le_mul_of_nonneg_left h w.le]

def factor (H : Side) (t : ℝ) := (|H.shift|+2*t)*2

theorem factor_pos (H : Side) (w : 0 < t) : 0 < factor H t := by
  unfold factor
  positivity

theorem gate_upper (l : ∀ X Y, E.f X = G.f Y → gate H t X = -gate J t Y)
    (w : 0 < t) (P Q : Point) :
    gate H t P + gate J t Q ≤ factor H t * dist (E.f P) (G.f Q) := by
  obtain ⟨Z,hz⟩ := E.onto (G.f Q)
  have c := gate_lip H w P Z
  rw [l _ _ hz] at c
  have d := closer E P Z
  rw [hz] at d
  unfold factor
  linarith only [c,mul_le_mul_of_nonneg_left d (show 0 ≤ |H.shift| + 2*t by positivity)]

#print axioms gate_upper
#print axioms closer
end TriangleTree.Book.Jacket
