import SolverWingWindow

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

structure Sample where
  window : Window
  along : Fin 4
  height : Fin 4
  horiz : ℝ
  level : ℝ

namespace Sample
variable (s : Sample) (X Y : Vec) (t : ℝ)

def weights := s.window.weights (s.horiz*X s.along) (s.level + X s.height)
def point (f : Face) := f.atPoint (s.weights X)

theorem first :
    (s.weights (X+t • Y)).a = (s.weights X).a + t*((s.weights Y).a - (s.weights 0).a) := by
  simp [weights,Window.weights,Window.apex,div_eq_mul_inv]
  ring

theorem final :
    (s.weights (X+t • Y)).b = (s.weights X).b + t*((s.weights Y).b - (s.weights 0).b) := by
  simp [weights,Window.weights,Window.upper,Window.apex,div_eq_mul_inv]
  ring

theorem mix (f : Face) :
    s.point (X+t • Y) f = s.point X f + t • (s.point Y f - s.point 0 f) := by
  ext <;> simp [point,Face.atPoint,s.first,s.final,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem depth :
    s.window.depth * (s.weights X).a + s.window.excess =
      s.level + X s.height - s.window.tilt*(s.horiz*X s.along) :=
  eq_sub_of_add_eq (s.window.lifting _ _)

def Clear : Prop := ∀ x : ℝ, |x| ≤ 1/12 → ∀ z : ℝ, |z| ≤ 1/12 →
    |s.horiz*x| + |(s.window.lo-s.window.tip) *
      (s.window.weights (s.horiz*x) (s.level+z)).a| < s.window.center - s.window.lo ∧
    |s.horiz*x| + |(s.window.hi-s.window.tip) *
      (s.window.weights (s.horiz*x) (s.level+z)).a| < s.window.hi - s.window.center

theorem inside (safe : s.Clear) (b : ∀ i, |X i| ≤ 1/12) : (s.weights X).middle :=
  s.window.middle _ _ (safe _ (b _) _ (b _)).1 (safe _ (b _) _ (b _)).2

#print axioms mix
end Sample
end TriangleTree.Crossing
