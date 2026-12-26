import SolverShellShiftUniform

noncomputable section
namespace PairedInteger.Strip.Topology.Uniform
open FreeNet.Distributed FreeNet.Distributed.Twelve
open ShellScale ShellScale.Local
set_option synthInstance.maxSize 512

structure Data {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (b : ℕ) (Z : Scheme I) (S : Scale I r D) : Prop where
  small : front b ≤ r
  vertices : ∀ i, Vertices (25000*Rational.budget b) (Z.sheet S 0 i)
  row : ∀ i, Parameters (25000*Rational.budget b) .left ((Z.board S).row i)
  col : ∀ i, Parameters (25000*Rational.budget b) .right ((Z.board S).col i)

end PairedInteger.Strip.Topology.Uniform
end
