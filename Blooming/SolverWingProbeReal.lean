import SolverWingMaterial
import SolverWingCarry
import SolverWingRoom

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale
namespace Chart

variable (c : Chart) (h : 0 < c.headroom) (i j : Fin 4) (level : ℝ)

def probe : Sample := ⟨c.window h,i,j,c.r^26,level⟩

theorem probe_point (b : Bool) (x : Vec) :
    (c.probe h i j level).point x (c.triangle b) =
      orient b (c.material (c.r^26*x i) (level+x j)) :=
  c.material_point h _ _ b

variable {H : ℝ}
theorem interpolation (a : Aperture (c.window h) c.r c.Z level)
    (x : Vec) (d : ∀ k, |x k| ≤ 1) (t : 32 ≤ H) :
    let w := (c.probe h i j level).weights x
    Blend c.r H w.b (1-w.a-w.b) (c.window h).fraction := by
  have f := a.blend (d i) (d j)
  have g (y : ℝ) (p : Bound c.r 2 32 y) : Bound c.r 2 H y :=
    ⟨le_trans p.pos t,p.size.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))⟩
  exact ⟨f.left,f.right,g _ f.first,g _ f.last⟩

theorem displaced (a : Aperture (c.window h) c.r c.Z level)
    (x : Vec) (d : ∀ k, |x k| ≤ 1) (t : 32 ≤ H)
    (P : SaddleShell.Placement) (b : Bool)
    {F G : ℝ} {u v : SaddleKin.V}
    (low : Deflection c.r H F u) (high : Deflection c.r H G v)
    (f : Bound c.r 44 (2*10000) F) (g : Bound c.r 44 (2*10000) G) :
    ∃ D, Ribbon c.r H (mean (c.window h).fraction F G) D ∧
      (c.probe h i j level).point x (transport P (moved (c.triangle b) b u v)) =
        P.f (orient b (c.material (c.r^26*x i) (level+x j)) + orient b D) := by
  have q : c.r ≤ 1 := by linarith only [a.scale.tiny]
  obtain ⟨D,m,k⟩ := evaluate_fan P (c.triangle b) b (c.probe h i j level) x
    (c.interpolation h i j level a x d t) c.pos.le q low high f g
  exact ⟨D,m,by rw [k,c.probe_point]⟩

#print axioms displaced
end Chart
end TriangleTree.Crossing
