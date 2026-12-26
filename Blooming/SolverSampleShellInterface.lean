import SolverSampleShellTransmit
import SolverSampleShellWedge

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {E G : Placement} {J : Side}

def plane (b : Bool) (H : Side) (P : Point) := (-line H P,sign b * P.2.2)

structure Joint (E G : Placement) (H J : Side) (μ φ : ℝ) (b : Bool) : Prop where
  angle : Aperture μ φ
  root : H.shift = -sign b * offset μ φ
  leaf : J.shift = -sign b * offset μ φ
  sections : ∀ P Q, E.f P = G.f Q →
    plane b H P = inLeaf φ (plane b J Q).1 (plane b J Q).2

namespace Joint

theorem opposite (g : Joint E G H J μ φ b) (m : E.f P = G.f Q) :
    gate H (thickness μ) P = -gate J (thickness μ) Q := by
  have e := miter_sign g.angle.aligned (g.sections P Q m)
  simp only [plane] at e
  rw [gate,gate,g.root,g.leaf]
  linarith only [e]

theorem zero {U : Point} (w : 0 < t)
    (d : gate H t U = 0) (e : U = placed t P) :
    H.slack P.1 P.2.1 P.2.2 = 0 := by
  rw [e,gate_at] at d
  exact (mul_eq_zero.mp d).resolve_left w.ne'

theorem at_facet (h : H.shift = -sign b * D) (t : ℝ)
    (z : H.slack P.1 P.2.1 P.2.2 = 0) :
    plane b H (placed t P) = (sign b*P.2.2*D,sign b*P.2.2*t) := by
  unfold Side.slack at z
  rw [h] at z
  simp only [plane,line,excess,placed]
  exact Prod.ext (by linarith only [z]) (by ring)

theorem cell_meet (g : Joint E G H J μ φ b)
    (w : 0 ≤ H.slack P.1 P.2.1 P.2.2)
    (x : 0 ≤ J.slack Q.1 Q.2.1 Q.2.2)
    (e : E.f (placed (thickness μ) P) = G.f (placed (thickness μ) Q)) :
    H.slack P.1 P.2.1 P.2.2 = 0 ∧
    J.slack Q.1 Q.2.1 Q.2.2 = 0 ∧ P.2.2 = Q.2.2 := by
  have u : 0 < thickness μ := sq_pos_of_pos (pow_pos g.angle.small.1 10)
  have l := g.opposite e
  rw [gate_at,gate_at,← mul_neg] at l
  have z := mul_left_cancel₀ u.ne' l
  have r : H.slack P.1 P.2.1 P.2.2 = 0 := by linarith only [w,x,z]
  have s : J.slack Q.1 Q.2.1 Q.2.2 = 0 := by linarith only [w,x,z]
  have y := g.sections _ _ e
  rw [at_facet g.root _ r,at_facet g.leaf _ s] at y
  have q := y.trans (miter_slice g.angle.aligned (sign b * Q.2.2))
  have c : sign b ≠ 0 := by cases b <;> norm_num [sign]
  exact ⟨r,s,mul_left_cancel₀ c (mul_right_cancel₀ u.ne' (Prod.mk.inj q).2)⟩

end Joint

#print axioms Joint.opposite
#print axioms Joint.cell_meet
end TriangleTree.Book.Jacket
