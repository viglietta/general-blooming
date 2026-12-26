import SolverSampleShellSlot
import SolverSampleShellWedge
import SolverSampleShellTransmit

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {m : Slot ι} {B : Option ι}

theorem offset_small (h : Aperture μ φ) : 2*offset μ φ ≤ μ/2 := by
  have l : μ^10 ≤ 1 := pow_le_one₀ h.small.1.le (by linarith [h.small.2])
  linarith only [h.upper,h.small.1,mul_le_of_le_one_left h.small.1.le l]

theorem remote (F : Panel L μ) (h : Aperture μ φ) (e : (L j).shift = -sign b * offset μ φ)
    {a : Bool} (m : RimAt L i P) (x : compatible L μ j b (some (a,i)))
    (v : τ ∈ Set.Icc (0:ℝ) 1) :
    (offset μ φ + (wall a (L j)).shift) * (cross a 1 P).2.2 * (1-τ) ≤
      (L j).slack P.1 P.2.1 P.2.2 := by
  by_cases z : a = b
  · subst a
    have r : (wall b (L j)).shift = -offset μ φ :=
      shifted (by rw [e]; ring)
    rw [r,add_neg_cancel,zero_mul,zero_mul]
    exact m.1.2 j
  have r : (wall a (L j)).shift = offset μ φ := by
    apply shifted
    rw [e]
    cases a <;> cases b <;> first | contradiction | norm_num [sign]
  have q : (cross a 1 P).2.2 ∈ Set.Icc (0:ℝ) 1 := (cross_cell a m.1).1
  have n := h.range.1
  rw [r,← two_mul]
  refine le_trans ?_ (F.far_support x.1 (fun y => z (x.2 y)) m)

  have l := mul_le_of_le_one_right (show 0 ≤ 2*offset μ φ by positivity) q.2
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) q.1)
    (sub_le_self _ v.1)).trans (l.trans (offset_small h))

def residual (L : ι → Side) (μ φ : ℝ) : Slot ι → ℝ
  | none => 1
  | some (a,i) => gateRate (wall a (L i)) (offset μ φ) (thickness μ)

theorem Part.residual_pos (p : Part L B μ P m) (h : Aperture μ φ) :
    0 < residual L μ φ m := by
  rcases m with _|⟨a,i⟩
  · exact one_pos
  exact gateRate_pos (p.pos h.small.1)
    (sq_pos_of_pos (pow_pos h.small.1 _)) (h.clearance p.2.1)

theorem Part.gate (p : Part L B μ P m)
    (F : Panel L μ) (h : Aperture μ φ) (e : (L j).shift = -sign b * offset μ φ)
    (x : compatible L μ j b m) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    residual L μ φ m * weight P m * (1-τ) ≤
      gate (L j) (thickness μ) (trace L (thickness μ) P m τ) := by
  have w : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  rcases m with _|⟨a,i⟩
  · simpa only [trace,weight,mul_zero,zero_mul] using gate_fixed p.cell w j
  exact gate_swing p.1 (p.pos h.small.1) w v (remote F h e p.1 x v)

#print axioms Part.residual_pos
#print axioms Part.gate
end TriangleTree.Book.Jacket
