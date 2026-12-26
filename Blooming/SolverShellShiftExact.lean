import SolverShellShiftUniform

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Real Complexity
open FiniteDrawing.FiniteZero
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {f g : Word → ℕ}

theorem height_cost (N : ℕ) (h : Unary f) : Unary (fun w => bitBound N (f w)) := by
  have a := Unary.const (2*((N^2+1)*(N+1)))
  exact (a.add (h.mul (Unary.const (N^2+N)))).mul (Unary.const ((N^2+N+1)*N))

theorem root_cost (n d : ℕ) (h : Unary f) :
    Unary (fun w => Minimum.bits n d (f w)) :=
  (height_cost ((2*d+1)^n) ((Unary.const d).add h)).add (Unary.const 1)

theorem value_cost (n d : ℕ) (h : Unary f) :
    Unary (fun w => Minimum.value_bits n d (f w)) :=
  root_cost (n+1) (2*(d+1)) (((Unary.const 2).mul (h.add (Unary.const 1))).add (Unary.const 1))

theorem local_cost (n d b : ℕ) (h : Unary f) :
    Unary (fun w => Minimum.RationalCost.exponent n d (f w) b) := by
  have v := (h.add (Unary.const (2*(n+1+b+1)))).add (Unary.const 1)
  exact (value_cost (n+1) (d+4) v).add h

theorem gap_cost (h : Unary f) : Unary (fun w => Local.gapBits (f w)) :=
  local_cost 18 10 13 (((Unary.const 14).mul h).add (Unary.const 10))

def separation (w : Word) := Local.separation (size w)
def chosenKey := key separation

theorem separation_cost : Unary separation := by
  have u := ((bits_cost.add size_cost).add (Unary.const 1000)).mul Unary.bound_plus_one
  have v := ((Unary.const 60).mul ((Unary.const 25000).mul u)).add (Unary.const 80)
  exact (gap_cost v).add (bits_cost.mul (Unary.const 47))

theorem chosen_cost : Unary chosenKey := key_cost separation_cost

theorem packet_poly : PolyTime (fun w => packet chosenKey (Source.Wire.writer w)) :=
  send chosen_cost

variable {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}

theorem packet_exact (s : Rational.Sampled (Z.board (admissible I).2)) :
    let w := Source.Wire.writer (Bridge.NCLWord.encode I)
    let k := chosenKey w
    ∃ B : Model I, B.Z = Z ∧ B.r = (frontLiteral w).eval ∧ B.D = (leverLiteral w).eval ∧
      cos B.σ = (cosine k).eval ∧ sin B.σ = (sine k).eval ∧
      B.μ = (thickness k (cap w.length + 1)).eval ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  obtain ⟨R⟩ : Nonempty (Z.Route (admissible I).2 (Scheme.bent I)) :=
    Angles.bending Z (admissible I).2 Scheme.direction
  exact full_packet (a:=separation) s (Local.clearance s R)

#print axioms separation_cost
#print axioms packet_poly
#print axioms packet_exact
end FreeNet.Distributed.Twelve.ShellScale.Code
