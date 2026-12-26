import SolverAxisTagUse
import SolverBandsGraph

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

abbrev Span (q : Poly) := {b : Band q // b.lo < b.hi}

def mid (b : Span q) := (b.val.lo + b.val.hi) / 2

theorem mid_mem (b : Span q) : mid b ∈ Ioo b.val.lo b.val.hi := by
  have lt := b.property
  unfold mid
  constructor <;> linarith

abbrev Nodes (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (q : Poly) :=
  Bool ⊕ ((b : Span q) × usedTags P h M N g (mid b))

theorem nodes_finite (nz : q ≠ 0) : Finite (Nodes P h M N g q) := by
  have : Finite (Band q) := Band.finite nz
  unfold Nodes Span
  infer_instance

variable (u : Atlas P h M N g q) (comp : IsCompact (locus n P))

include u comp in
theorem Atlas.piece (b : Span q) : Interval P h M N g b.val.lo b.val.hi (mid b) :=
  u.interval comp b.val.clear (mid_mem b)

def Atlas.node {x y : Fin n → ℝ} (hx : x ∈ locus n P) (hy : y ∈ locus n P) :
    Nodes P h M N g q → Track (locus n P) (onVector n h)
  | .inl false => Track.single _ hx
  | .inl true => Track.single _ hy
  | .inr ⟨b,j⟩ => (u.piece comp b).byIndex j

#print axioms nodes_finite

end
end Bridge.Workspace.Param
