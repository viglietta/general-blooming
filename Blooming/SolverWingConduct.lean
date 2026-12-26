import SolverWingMeet
import SolverWingGuarded

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleShell (Placement)
open FanSample (center)
namespace Station
variable {E F : Type} [Fintype E] [Fintype F] {N M : ℕ}
    {x : Station E N} {y : Station F M}
    {s t Z H σ u v l w ε : ℝ} {P Q : Placement}
    {α : Type} {f : α → Face} {i j : α}
    {m : MotionData x.r H} {n : MotionData y.r H}

theorem experiment (o : x.Opposed y) (a : |s| ≤ 4) (b : |t| ≤ 4)
    (c : x.p.Covers t) (d : y.p.Covers s)
    (e : Tolerance x.r H Z ε) (g : 32 ≤ H) (h : 2*σ ≤ x.r^44)
    (p : Support x.r σ (center x.i) (center x.j) u Z ε P)
    (q : Support y.r σ (center y.j) (center y.i) v Z ε Q)
    (A : x.posed c e.zoom m s false P = f i)
    (B : y.posed d e.zoom n t true Q = f j) (ne : i ≠ j) :
    Experiment f x.r Z ε (σ*u) (σ*v) (m.loss x.p t) (n.loss y.p s)
      (x.p.height t) (y.p.height s) := by
  obtain ⟨l₀,l₁⟩ := m.nonnegative x.p t c
  obtain ⟨r₀,r₁⟩ := n.nonnegative y.p s d
  have cap : 20000*y.r^44 = 20000*x.r^44 := by rw [o.scale]
  refine ⟨e.pos,e.zoom,l₀,r₀,l₁,r₁.trans_eq cap,?_⟩
  intro L R u₁ v₁ eq
  exact meet o a b c d e g h p q A B ne u₁ v₁ eq

#print axioms experiment
end Station
end TriangleTree.Crossing
