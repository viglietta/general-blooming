import SectionAxes
import ShellCoRotate

noncomputable section
namespace FreeNet
open SaddleKin SaddleShell Real Set

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}

structure Fitted (G : Network E V) (j₀ : V) (a : E → Bool) (C : Cuts F) : Prop where
  phase : F.φ = incl (advance (G.start a))
  fronts : ∀ i, (F.panel (some i)).front = front G j₀ ((rig E V).angles (G.start a)) i
  sectionEq : ∀ i P,
    (((axisFrame i).basis P).1,((axisFrame i).basis P).2.1) = F.proj i P
  gap : F.η = (rho E V)^47
  bridge : ∀ Q ∈ Cuts.Mark.bridgeFoot C, Q.1+Q.2.1 = -17*(1/(rho E V)^40)/10

namespace Fitted
variable (B : Fitted G j₀ a C)

def axes : Axes F where
  basis i := (axisFrame i).basis
  sectionEq := B.sectionEq
  isometry i := (axisFrame i).rigid

theorem oriented (x : Pin E V → ℝ) (i : Pin E V) (P : Point)
    (hp : P ∈ (F.panel (some i)).front) :
    B.axes.rotate i 0 0 (incl x i) P ∈ front G j₀ (asSpin x) i := by
  rw [B.fronts,← start_angles] at hp
  obtain ⟨⟨y,z⟩,hy,rfl⟩ := hp
  refine ⟨(y,z),hy,?_⟩
  unfold Axes.rotate
  rw [B.phase]
  apply (B.axes.basis i).injective
  rw [Homeomorph.apply_symm_apply]
  exact (exact_turn i (advance (G.start a)) x y z).symm

theorem safe {x : Pin E V → ℝ} (h : x ∈ corridor G j₀) :
    B.axes.Safe C (incl x) := by
  refine ⟨h.1.angle,?_,?_⟩
  · intro i j ne P hp Q hq
    rw [B.gap]
    exact h.2.2 i j ne _ (B.oriented x i P hp) _ (B.oriented x j Q hq)
  · intro i P hp Q hq
    rw [B.gap]
    exact remote G j₀ x i (B.oriented x i P hp) (B.bridge Q hq)

theorem flat_safe : B.axes.Safe C (fun _ => π) := by
  rw [← end_incl]
  exact B.safe (sweep_corridor G j₀).target_mem

theorem motion (hs : ∀ j, (G.gate j).simple) (hp : G.protectedOR)
    (ha : G.legal a) (run : Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) :
    JoinedIn {α | B.axes.Safe C α} F.φ (fun _ => π) := by
  rw [B.phase,← end_incl]
  apply (((corridor_iff G j₀ hs hp ha).mpr run).map continuous_incl.continuousOn).mono
  rintro _ ⟨x,hx,rfl⟩
  exact B.safe hx

end Fitted
#print axioms FreeNet.Fitted.motion
end FreeNet
