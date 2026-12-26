import SolverSampleShellStation
import SolverSampleShellInterface
import SolverSampleShellRemote
import SolverSampleShellLocal

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Set

theorem Joint.reverse {E G : Placement} {J : Side} (g : Joint E G H J μ φ b) :
    Joint G E J H μ φ b := by
  refine ⟨g.angle,g.leaf,g.root,?_⟩
  intro P Q e
  rw [g.sections _ _ e.symm]
  generalize plane b J P = X
  simp only [inLeaf]
  exact Prod.ext (by linear_combination -X.1 * Real.sin_sq_add_cos_sq φ)
    (by linear_combination -X.2 * Real.sin_sq_add_cos_sq φ)

namespace Station

theorem same {n : ℕ} {M : Profile n μ} {B : Option (Fin (n+1))}
    {l r : Slot (Fin (n+1))} (a : Part M.K B μ P l)
    (d : Part M.K B μ Q r) (k : l ≠ r) :
    Beats ⟨n,M,B,l⟩ ⟨n,M,B,r⟩ := by
  obtain ⟨c,f,u⟩ := holds M.F M.positive a d k
  refine ⟨c/2,half_pos f,?_⟩
  intro X Y s p q z
  have v := u X Y (1-s) p q ⟨sub_nonneg.mpr z.2,sub_lt_self _ z.1⟩
  rw [sub_sub_cancel] at v
  have g := v.trans (closer M.E _ _)
  change c / 2 * weight X l * s ≤ dist (M.E.f (trace M.K (thickness μ) X l (1-s)))
    (M.E.f (trace M.K (thickness μ) Y r (1-s)))
  linarith only [g]

variable {U V : Station μ}

theorem neighbor {i : Fin (U.n+1)} {j : Fin (V.n+1)}
    (g : Joint U.M.E V.M.E (U.M.K i) (V.M.K j) μ φ b)
    (a : compatible U.M.K μ i b U.tag) (d : compatible V.M.K μ j b V.tag)
    (p : U.contains P) : Beats U V := by

  have w := U.M.positive
  have f := factor_pos (U.M.K i) w
  have r := Part.residual_pos p g.angle
  refine ⟨_,div_pos r f,?_⟩
  intro X Y u x y z
  have v : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr z.2,sub_le_self _ z.1.le⟩
  have l := Part.gate x U.M.F g.angle g.root a v
  have k := Part.gate y V.M.F g.angle g.leaf d v
  rw [sub_sub_cancel] at l k
  have c := gate_upper (fun P Q e => g.opposite (P:=P) (Q:=Q) e) w
    (trace U.M.K (thickness μ) X U.tag (1-u))
    (trace V.M.K (thickness μ) Y V.tag (1-u))
  have s := mul_nonneg (mul_nonneg (Part.residual_pos y g.angle).le (Part.nonneg y)) z.1.le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ f,mul_comm _ (factor _ _)]
  exact le_trans (le_add_of_le_of_nonneg l (s.trans k)) c

#print axioms same
#print axioms neighbor
end Station
end TriangleTree.Book.Jacket
