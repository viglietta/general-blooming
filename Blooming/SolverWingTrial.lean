import SolverWingResidual

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable {α : Type} {P : α → Face}
    (p : Pair) {l r : α}

structure Ready : Prop where
  near : Near p.residual (1/20)
  left : p.L.Clear
  right : p.R.Clear

def trial (ok : p.Ready) (hl : p.a = P l) (hr : p.b = P r) (ne : l ≠ r) : Trial P where
  left := l
  right := r
  distinct := ne
  F := p.residual
  near := ok.near
  X := p.L.weights
  Y := p.R.weights
  solve x h := by
    rw [← hl,← hr]
    exact (p.coincide h).1
  fit x b := ⟨p.L.inside x ok.left b,p.R.inside x ok.right b⟩
  first := p.L.window.depth
  second := p.R.window.depth
  pos := ⟨p.L.window.behind,p.R.window.behind⟩

def margin (s : Sample) (x : Vec) :=
  s.level + x s.height - s.window.tilt*(s.horiz*x s.along) - s.window.excess

theorem positive (s : Sample) (x : Vec) :
    s.window.depth * (s.weights x).a = margin s x :=
  eq_sub_of_add_eq (s.depth x)

theorem hit (ok : p.Ready) (hl : p.a = P l) (hr : p.b = P r) (ne : l ≠ r)
    (check : ∀ x, p.check x = 0 → (∀ i, |x i| ≤ 1/12) →
      0 < margin p.L x ∧ 0 < margin p.R x) : ¬ Safe P := by
  apply (p.trial ok hl hr ne).collision
  intro x ez hx
  have a := check x ez hx
  rw [← positive,← positive] at a
  exact a

#print axioms hit
end Pair
end TriangleTree.Crossing
