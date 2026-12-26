import SolverSampleShellLaw

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

theorem residual_floor {B : Option ι} {m : Slot ι}
    (h : Aperture μ φ) (p : Part L B μ P m) :
    (thickness μ)^2 / 2 ≤ residual L μ φ m := by
  have t := thick h.small
  rcases m with _|⟨b,i⟩
  · exact le_trans (half_le_self (sq_nonneg _)) (pow_le_one₀ t.1.le t.2)
  have d := p.pos h.small.1
  have a : (thickness μ)^2/(wall b (L i)).shift ≤ thickness μ/10 := by
    rw [div_le_iff₀ d]
    linarith only [mul_le_mul_of_nonneg_left
      ((flat h.small).trans p.2.1.le) t.1.le]
  change _ ≤ gateRate _ _ _
  unfold gateRate
  linarith only [mul_le_mul_of_nonneg_left a t.1.le,
    mul_le_mul_of_nonneg_left h.lower.le t.1.le,sq_nonneg (thickness μ)]

theorem factor_bound (h : Panel L μ) (R : ℝ) (i : ι) :
    force μ R * factor (L i) (thickness μ) ≤ (thickness μ)^2/2 := by
  have k : factor (L i) (thickness μ) ≤ 6 := by
    unfold factor
    linarith only [(h.bounded i).trans (slope h.small),(thick h.small).2]
  linarith only [mul_le_mul_of_nonneg_left k (force_pos h.small R).le,force_bound h.small R,
    force_pos h.small R]

open Station Set
variable {U V : Station μ}

def Strong (U V : Station μ) :=
  ∀ R, Sized U.M R → ∀ P Q u, U.contains P → V.contains Q → u ∈ Ioc (0:ℝ) 1 →
    force μ R * U.arm P * u ≤ dist (U.atTime P u) (V.atTime Q u)

theorem facing {i : Fin (U.n+1)} {j : Fin (V.n+1)}
    (g : Joint U.M.E V.M.E (U.M.K i) (V.M.K j) μ φ b)
    (a : compatible U.M.K μ i b U.tag) (d : compatible V.M.K μ j b V.tag) : Strong U V := by
  intro R _ X Y u x y z
  have v : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr z.2,sub_le_self _ z.1.le⟩
  have l := Part.gate x U.M.F g.angle g.root a v
  have k := Part.gate y V.M.F g.angle g.leaf d v
  rw [sub_sub_cancel] at l k
  have c := gate_upper (fun P Q e => g.opposite (P:=P) (Q:=Q) e) U.M.positive
    (trace U.M.K (thickness μ) X U.tag (1-u))
    (trace V.M.K (thickness μ) Y V.tag (1-u))
  have s := mul_nonneg (mul_nonneg (Part.residual_pos y g.angle).le (Part.nonneg y)) z.1.le
  apply le_of_mul_le_mul_left _ (factor_pos (U.M.K i) U.M.positive)
  rw [← mul_assoc,← mul_assoc,mul_comm (factor _ _) (force _ _)]
  have e := (factor_bound U.M.F R i).trans (residual_floor g.angle x)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (Part.nonneg x))
    z.1.le).trans (le_trans (le_add_of_le_of_nonneg l (s.trans k)) c)

theorem remote (h : ∀ P Q u, U.contains P → V.contains Q → u ∈ Icc (0:ℝ) 1 →
    SaddleShell.radius μ ≤ dist (U.atTime P u) (V.atTime Q u)) : Strong U V := by
  intro R _ P Q u p q z
  have l := U.M.F.small
  have w := force_pos l R
  have t : thickness μ ≤ SaddleShell.radius μ/2 :=
    (SaddleShell.thickness l (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity)))).le
  have f : force μ R ≤ SaddleShell.radius μ := by
    have m := thick l
    linarith only [t,m.1,force_bound l R,mul_le_of_le_one_right m.1.le m.2]
  exact (mul_le_of_le_one_right (mul_nonneg w.le (Part.nonneg p)) z.2).trans
    (((mul_le_of_le_one_right w.le (unit_arm p)).trans f).trans (h P Q u p q ⟨z.1.le,z.2⟩))

#print axioms facing
#print axioms remote
end Gauge
end TriangleTree.Book.Jacket
