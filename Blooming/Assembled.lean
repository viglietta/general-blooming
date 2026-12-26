import DockFrame
import ShellFull

noncomputable section
namespace FreeNet
open SaddleKin SaddleShell Real Set

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}

structure Attach (C : Cuts F) : Prop where
  root : ∀ P, (landing E V).basis ((F.panel none).E.f P) = bridgeCoordinates C.line P
  offset : C.line.shift ∈ Icc (μ^10) ((1+μ^4)*μ^10)
  others : ∀ j, j ≠ C.bridge → 0 < ((F.panel none).K j).shift →
    ((F.panel none).K j).shift ∈ Icc ((1-μ^4)*μ^10) (μ^10)

namespace Fitted
variable (B : Fitted G j₀ a C) (D : Attach C)

def dock : Docking B.axes C where
  frame := (landing E V).basis
  isometry := (landing E V).rigid
  root := D.root
  shared i P := (shared_level i P).trans (congrArg Prod.snd (B.sectionEq i P))
  remote := by
    intro i P hp
    have e := B.oriented flat i P hp
    rw [end_incl] at e
    rw [B.gap]
    exact landing_gap G j₀ i _ e
  offset := D.offset
  others := D.others

theorem schedule (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) (run : Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) :
    Nonempty (Schedule B.axes C) := by
  obtain ⟨p,h⟩ := B.motion hs hp ha run
  refine ⟨p.extend,fun i => (continuous_apply i).comp p.continuous_extend,
    p.extend_zero,p.extend_one,?_⟩
  intro t ht
  rw [p.extend_apply ht]
  exact h _

theorem target {m n} (p : C.Mark m) (q : C.Mark n) :
    let W := B.dock D
    (W.frame (W.net p)).2.1 = 0 ∧
    (W.net p = W.net q → (F.panel m).physical p.pos = (F.panel n).physical q.pos) :=
  (B.dock D).flat_net B.flat_safe p q

theorem assembled (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) (run : Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) :
    (∃ b : Metric.closedBall center3 (1/2) ≃ₜ F.solid,
     ∃ s : Metric.sphere center3 (1/2) ≃ₜ F.skin,
       ∀ P, (s P : Point) = (b ⟨P.1,Metric.sphere_subset_closedBall P.2⟩ : Point)) ∧
    ∃ M : Motion (B.dock D), F.skin = {R | ∃ m, ∃ p : C.Mark m, M.move p 0 = R} := by
  obtain ⟨S⟩ := B.schedule hs hp ha run
  exact closed_shell S (B.dock D)

end Fitted

#print axioms FreeNet.Fitted.assembled
#print axioms FreeNet.Fitted.target
end FreeNet
