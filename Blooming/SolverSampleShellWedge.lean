import SolverSampleShellSpeed

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

def gate (H : Side) (t : ℝ) (U : Point) := H.shift*U.2.2 - t*line H U

def gateRate (I : Side) (D t : ℝ) := t*(D-t^2/I.shift)

theorem gateRate_pos (a : 0 < I.shift) (d : 0 < t) (l : t^2 < I.shift*D) :
    0 < gateRate I D t :=
  mul_pos d (sub_pos.mpr ((div_lt_iff₀ a).mpr (by linarith only [l])))

@[simp] theorem gate_cross (b : Bool) (H : Side) (t : ℝ) (U : Point) :
    gate (wall b H) t (cross b t U) = gate H t U := by
  cases b <;> simp [gate,wall,line,excess,cross]; ring

theorem gate_at (H : Side) (t : ℝ) (P : Point) :
    gate H t (placed t P) = t*H.slack P.1 P.2.1 P.2.2 := by
  simp only [gate,placed,line,excess,Side.slack]
  ring

theorem gate_fixed (m : P ∈ cell L) (w : 0 < t) (j : ι) :
    0 ≤ gate (L j) t (placed t P) := by
  rw [gate_at]
  exact mul_nonneg w.le (m.2 j)

theorem gate_pose (H I : Side) (t τ : ℝ) (P : Point) :
    gate H t (pose I t τ P) =
      t*(H.slack P.1 P.2.1 P.2.2 - H.shift*P.2.2*(1-τ) -
        P.2.2*gain I.shift t τ*cosine H I) := by
  rw [gate,line_push]
  simp only [pose,line,excess,Side.slack]
  ring

theorem gate_moving (P : Point) (p : 0 ≤ P.2.2)
    (a : 0 < I.shift) (w : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1)
    (l : (D+H.shift)*P.2.2*(1-τ) ≤ H.slack P.1 P.2.1 P.2.2) :
    gateRate I D t * P.2.2 * (1-τ) ≤ gate H t (pose I t τ P) := by
  have u : gain I.shift t τ ≤ t^2/I.shift*(1-τ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    exact gain_bound _ _ v
  have c := mul_le_of_le_one_right (mul_nonneg p (gain_nonneg a t v)) (cosine_le H I)
  rw [gate_pose,gateRate,mul_assoc t,mul_assoc t]
  apply mul_le_mul_of_nonneg_left _ w.le
  linarith only [l,c,mul_le_mul_of_nonneg_left u p]

theorem gate_swing (m : RimAt L i P)
    (a : 0 < (wall b (L i)).shift) (w : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1)
    (l : (D+(wall b H).shift)*(cross b 1 P).2.2*(1-τ) ≤
      H.slack P.1 P.2.1 P.2.2) :
    gateRate (wall b (L i)) D t * (cross b 1 P).2.2 * (1-τ) ≤
      gate H t (swing b (L i) t τ P) := by
  rw [← gate_cross b,swing_face]
  exact gate_moving _ (m.exchange b).1.1.1 a w v (l.trans_eq (wall_slack b H P).symm)

#print axioms gate_swing
#print axioms gate_fixed
end TriangleTree.Book.Jacket
