import SolverWingPrecision
import AcyclicBook

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable {α : Type} {P : α → Face} {p : Pair} {l r : α} {ε : ℝ}
    (a : p.Precise ε) (hl : p.a = P l) (hr : p.b = P r) (ne : l ≠ r)

theorem logical (t : 4*ε ≤ 1/128)
    (L : 0 ≤ p.L.level) (R : 0 ≤ p.R.level)
    (u : p.L.window.excess ≤ -1/64) (v : p.R.window.excess ≤ -1/64) :
    LogicTest (p.trial a.ready hl hr ne) := by
  intro x h _
  exact ⟨_,_,_,_,L,R,u,v,(a.error _ a.tiltL h).trans t,(a.error _ a.tiltR h).trans t⟩

theorem terminal {q u e f g : ℝ} (hq : |q| ≤ 4) (hu : 1 ≤ u) (he : 0 ≤ e) (hg : 0 ≤ g)
    (L : p.L.level = gain q u e f - 5) (R : p.R.level = g+5)
    (low : p.L.window.excess ≤ 3) (high : p.R.window.excess ≤ 3) :
    TerminalTest (p.trial a.ready hl hr ne) f := by
  intro x h _
  have b : 4*ε ≤ 1 := by linarith only [a.small]
  have c := a.error _ a.tiltL h
  have d := a.error _ a.tiltR h
  rw [L] at c
  rw [R] at d
  exact ⟨_,_,_,_,_,_,hq,hu,he,hg,low,high,c.trans b,d.trans b⟩

open Book
variable {E L R J K : Type} [Fintype E] [Fintype L] [Fintype R]
  [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem guard (M : Machine E L R J K) (s : J → ℝ) (t : K → ℝ) (z : ℝ) (i : E)
    {u v : ℝ} (x : 0 ≤ u) (y : 0 ≤ v) (bound : 4*ε ≤ M.slack/8)
    (left : p.L.level = u - M.gap s t z i / 2)
    (right : p.R.level = v - M.gap s t z i / 2)
    (l₀ : p.L.window.excess = M.slack/16) (r₀ : p.R.window.excess = M.slack/16) :
    M.Check s t z (p.trial a.ready hl hr ne) i := by
  intro w h _
  have c := a.error _ a.tiltL h
  have d := a.error _ a.tiltR h
  have diff (b c k : ℝ) : b+c-k = b-(k-c) := by ring
  rw [left,l₀,diff] at c
  rw [right,r₀,diff] at d
  exact ⟨u,v,x,y,c.trans bound,d.trans bound⟩

#print axioms logical
#print axioms terminal
#print axioms guard
end Pair
end TriangleTree.Crossing
