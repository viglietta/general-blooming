import StripRobustCheck

noncomputable section
namespace SaddleMount.DividerPose.Scene
open SaddleKin SupportGuard GuardChord
open DividerSolve (Vec)
set_option maxHeartbeats 420000

namespace Patch
variable {C : Scene} (p : Patch C) {D ξ : ℝ} {T : ℕ → ℝ} {X : Vec}

theorem test (e : C.Ready D T) (hx : Inside X) (hξ : |ξ| ≤ C.r^44/100) :
    ∀ k, |p.residual ξ X k - X k| ≤ 1/20 := by
  have l : Approx _ _ _ _ _ (C.rawL X) 0 (X 0) (X 2) := left_approx e.left e.right hx
  have r : Approx _ _ _ _ _ (C.rawR X) (X 1) 0 (X 3) := right_approx e.left e.right hx
  obtain ⟨lx,ly,lz⟩ := e.driftL hx
  obtain ⟨rx,ry,rz⟩ := e.driftR hx
  have hr := e.left.pos
  obtain ⟨a,b,c⟩ := p.nearL X hx
  obtain ⟨d,f,g⟩ := p.nearR X hx
  intro k
  change |p.check ξ X k-X k| ≤ 1/20
  fin_cases k <;> simp [check,target, -one_div]
  · apply normalize_error (pow_pos hr 28)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.2.1,abs_le.mp r.2.1,abs_le.mp ly,abs_le.mp ry,abs_le.mp b,abs_le.mp f,e.left.drop 51 28,pow_pos hr 28]
  · apply normalize_error (pow_pos hr 28)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.1,abs_le.mp r.1,abs_le.mp lx,abs_le.mp rx,abs_le.mp a,abs_le.mp d,e.left.drop 51 28,pow_pos hr 28]
  · apply normalize_error (pow_pos hr 44)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp l.2.2,abs_le.mp lz,abs_le.mp c,abs_le.mp hξ,e.left.drop 51 44,
      pow_pos hr 44]
  · apply normalize_error (pow_pos hr 44)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp r.2.2,abs_le.mp rz,abs_le.mp g,abs_le.mp hξ,e.left.drop 51 44,
      pow_pos hr 44]

theorem solve (e : C.Ready D T) (hξ : |ξ| ≤ C.r^44/100) :
    ∃ X, Inside X ∧ p.left X = p.right X ∧ (p.left X).z = C.target ξ := by
  obtain ⟨X,hX,_,small⟩ := DividerSolve.cube_solve le_rfl (F:=p.residual ξ)
    (fun _ hx => p.test e hx hξ)
  exact ⟨X,fun i => (small i).2.1.trans (by norm_num),p.zero_means ξ X e.left.pos hX⟩


end Patch
#print axioms Patch.solve
end SaddleMount.DividerPose.Scene
end
