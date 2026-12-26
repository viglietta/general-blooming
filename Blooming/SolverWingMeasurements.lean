import SolverWingAlign

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin (V)
namespace Pair

variable {p : Pair} {r Z ε i j : ℝ}
def Survey (p : Pair) (r Z ε i j : ℝ) :=
  ∀ x : Vec, (∀ k, |x k| ≤ 1) →
    (|(p.L.point x p.a).1-i| ≤ r^26*ε/2 ∧
     |(p.L.point x p.a).2.1-(j+r^26*x 0)| ≤ r^26*ε/2 ∧
     |(p.L.point x p.a).2.2-(p.target+Z*x 2)| ≤ Z*ε) ∧
    (|(p.R.point x p.b).1-(i+r^26*x 1)| ≤ r^26*ε/2 ∧
     |(p.R.point x p.b).2.1-j| ≤ r^26*ε/2 ∧
     |(p.R.point x p.b).2.2-(p.target-Z*x 3)| ≤ Z*ε)

theorem surveyed (s : Survey p r Z ε i j) (a : p.lateral = r^26)
    (b : p.vertical = Z) (m : ε ≤ 1/20)
    (c : p.L.Clear) (d : p.R.Clear)
    (f : |p.L.window.tilt*p.L.horiz| ≤ 1) (g : |p.R.window.tilt*p.R.horiz| ≤ 1) :
    p.Precise ε := by
  have h (x : Vec) (u : ∀ k, |x k| ≤ 1) : p.Sampled ε x := by
    obtain ⟨⟨xl,yl,zl⟩,⟨xr,yr,zr⟩⟩ := s x u
    apply Alignment.measure (i:=i) (j:=j)
    constructor <;> simp only [a,b] <;> assumption
  refine p.five (h 0 (by simp)) (fun l => h _ ?_) m c d f g
  intro k
  by_cases e : k = l
  · simp [axis,e]
  simp [axis,Pi.single_eq_of_ne e]

#print axioms surveyed
end Pair
end TriangleTree.Crossing
