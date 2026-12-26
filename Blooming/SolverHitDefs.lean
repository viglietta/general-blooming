import SolverDegree

namespace Bridge.Workspace.Walk

def segment (A : ℕ → ℕ → ℤ) (S : Finset ℕ) (i j : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => A i j
  | n+2 => ∑ k ∈ S, A i k * segment A S k j (n+1)

end Bridge.Workspace.Walk
