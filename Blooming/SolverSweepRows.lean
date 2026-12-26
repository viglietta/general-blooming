import SolverSweepOpen
import SolverSweepPaired

namespace FiniteDrawing.FiniteZero.Sweep
open Filter Topology Set Thom Bridge.Workspace.Extremum
variable {n D m L M N d : ℕ} {P : (Fin n → ℝ) → ℝ} {t : (Fin n → ℝ) → ℝ}
    {p : Rows} {c : ℕ → ℕ → ℕ → ℝ} {I : Set ℝ}

theorem regular_rows (hp : Degree D P)
    (comp : IsCompact {x | P x = 0}) (cont : ContinuousOn t {x | P x = 0})
    (extrema : Both {x | P x = 0} t m L p)
    (law : ∀ a, Uniform (pairSet {x | P x = 0} t a) (pairedCost n)
        M N (atParameter d c a) (· ≤ ·))
    {l u j : ℕ} (hl : l < (m+1)^(n+1)) (hu : u < (M+1)^(n+n+1)) (hj : j ≤ N)
    (low : ∀ b < j, ∀ i ≤ d, c u b i = 0) (op : IsOpen I)
    (clear : ∀ a ∈ I, value L (p l) a ≠ 0 ∧ value d (c u j) a ≠ 0) :
    Regular {x | P x = 0} t I := by
  have no : NoExtrema {x | P x = 0} t I :=
    extrema.no_extrema I (fun a ha => ⟨l,hl,(clear a ha).1⟩)
  apply polynomial_regular hp comp cont op no
  apply gap_of_minima comp cont (cost_cont n) (by simp [cost]) cost_pos
  intro a ha
  obtain ⟨δ,hδ,ok⟩ := two_gap_at hj low (clear a ha).2
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ok] with b safe
  intro v vp vs min
  exact safe v vp vs (paired_law law b v min u hu)

#print axioms regular_rows
end FiniteDrawing.FiniteZero.Sweep
