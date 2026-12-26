import SolverWingAllowance
import SolverWingConduct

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

private theorem canProbe (u : ℝ) (o : x.Opposed y) (a : |s| ≤ 4) (b : |t| ≤ 4)
    (c : x.p.Covers t) (d : y.p.Covers s)
    (e : Tolerance x.r H Z ε) (g : 32 ≤ H) (h : 2*σ ≤ x.r^44)
    (L : |Z*l| ≤ 30000*x.r^44) :
    (x.setup c e.zoom).Test m (x.positive c e.zoom) s (y.setup d e.zoom).a σ u l ε := by
  have p₀ : 0 < Z := e.zoom
  have right := y.site d p₀ b

  exact x.test (u:=u) c p₀ m a (B:=(y.setup d p₀).a)
    (by rw [← o.scale,← o.right]; exact right) e g h L

theorem stableMeet (small : ε ≤ 1/24) (o : x.Opposed y) (a : |s| ≤ 4) (b : |t| ≤ 4)
    (c : x.p.Covers t) (d : y.p.Covers s)
    (e : Tolerance x.r H Z ε) (g : 32 ≤ H) (h : 2*σ ≤ x.r^44)
    (p : Support x.r σ (center x.i) (center x.j) u Z ε P)
    (q : Support y.r σ (center y.j) (center y.i) v Z ε Q)
    (A : NearFace (x.r^47) (x.posed c e.zoom m s false P) (f i))
    (B : NearFace (x.r^47) (y.posed d e.zoom n t true Q) (f j)) (ne : i ≠ j)
    (L : |Z*l| ≤ 30000*x.r^44) (R : |Z*w| ≤ 30000*x.r^44)
    (eq : Z*l - m.loss x.p t + σ*u = -Z*w + n.loss y.p s + σ*v) :
    Witness f ε l w (x.r^44*x.p.height t/Z) (x.r^44*y.p.height s/Z) := by
  have p₀ : 0 < Z := e.zoom
  have ey : Tolerance y.r H Z ε := o.scale.symm ▸ e
  have R' : |Z*w| ≤ 30000*y.r^44 := by rw [o.scale]; exact R
  have h' : 2*σ ≤ y.r^44 := by rw [o.scale]; exact h
  have X := canProbe (m:=m) u o a b c d e g h L
  have Y := canProbe (x:=y) (y:=x) (m:=n) v ⟨o.scale.symm,o.right.symm,o.left.symm⟩ b a d c ey g h' R'
  have z : Z*l - m.amount ((x.setup c p₀).window (x.positive c p₀)) + σ*u =
      -Z*w + n.amount ((y.setup d p₀).window (y.positive d p₀)) + σ*v := by
    rw [x.loss_eq,y.loss_eq]
    exact eq
  rw [show x.r^44*y.p.height s/Z = y.r^44*y.p.height s/Z by rw [o.scale]]
  exact Chart.robust small (f:=f) (i:=i) (j:=j) (c:=x.setup c p₀) (d:=y.setup d p₀)
    (m:=m) (n:=n) (h:=x.positive c p₀) (k:=y.positive d p₀) (l:=l) (w:=w) (P:=P) (Q:=Q)
    (ξ:=-Z*w+n.amount ((y.setup d p₀).window (y.positive d p₀))+σ*v)
    (σ:=σ) (u:=u) (v:=v) (ε:=ε) ⟨o.scale,o.left,o.right,rfl⟩ X Y p q z rfl A B ne

theorem stableExperiment (small : ε ≤ 1/24) (o : x.Opposed y) (a : |s| ≤ 4) (b : |t| ≤ 4)
    (c : x.p.Covers t) (d : y.p.Covers s)
    (e : Tolerance x.r H Z ε) (g : 32 ≤ H) (h : 2*σ ≤ x.r^44)
    (p : Support x.r σ (center x.i) (center x.j) u Z ε P)
    (q : Support y.r σ (center y.j) (center y.i) v Z ε Q)
    (A : NearFace (x.r^47) (x.posed c e.zoom m s false P) (f i))
    (B : NearFace (x.r^47) (y.posed d e.zoom n t true Q) (f j)) (ne : i ≠ j) :
    Experiment f x.r Z ε (σ*u) (σ*v) (m.loss x.p t) (n.loss y.p s)
      (x.p.height t) (y.p.height s) := by
  obtain ⟨l₀,l₁⟩ := m.nonnegative x.p t c
  obtain ⟨r₀,r₁⟩ := n.nonnegative y.p s d
  have cap : 20000*y.r^44 = 20000*x.r^44 := by rw [o.scale]
  refine ⟨e.pos,e.zoom,l₀,r₀,l₁,r₁.trans_eq cap,?_⟩
  intro L R u₁ v₁ eq
  exact stableMeet small o a b c d e g h p q A B ne u₁ v₁ eq

#print axioms stableExperiment
end Station
end TriangleTree.Crossing
