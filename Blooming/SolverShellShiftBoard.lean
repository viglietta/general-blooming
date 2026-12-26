import SolverShellShiftExact
import DividerBoard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open Real Complexity
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}

theorem Rational.selected {r : ℝ} (B : Board Z r) : Rational.Sampled B := by
  constructor
  · intro l v
    rw [← B.bladeL_generators]
    exact (B.bladeL l).subset v.property
  · intro k v
    rw [← B.bladeR_generators]
    exact (B.bladeR k).subset v.property

namespace Code
def Matches (w : Word) (B : Model I) :=
  B.r = (frontLiteral w).eval ∧ B.D = (leverLiteral w).eval ∧
  cos B.σ = (cosine (chosenKey w)).eval ∧ sin B.σ = (sine (chosenKey w)).eval ∧
  B.μ = (thickness (chosenKey w) (cap w.length + 1)).eval

theorem fixed_packet (Z : Scheme I) :
    ∃ B : Model I, B.Z = Z ∧ Matches (Source.Wire.wiring I) B ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  have u := packet_exact (Rational.selected (Z.board (admissible I).2))
  dsimp only at u
  rw [Source.Wire.writer_spec] at u
  obtain ⟨B,z,x,y,c,s,m,q,t⟩ := u
  exact ⟨B,z,⟨x,y,c,s,m⟩,q,t⟩

theorem every_source (I : SingleCut.Instance n) :
    ∃ B : Model I, Matches (Source.Wire.wiring I) B ∧ B.X.ClosedGeometry ∧
      B.X.snapshot = B.staticInput ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  obtain ⟨Z⟩ := scheme I
  obtain ⟨B,_,h,f,q⟩ := fixed_packet Z
  exact ⟨B,h,B.geometry,B.canonical,f,q⟩

#print axioms Rational.selected
#print axioms fixed_packet
#print axioms every_source
end Code
end FreeNet.Distributed.Twelve.ShellScale
