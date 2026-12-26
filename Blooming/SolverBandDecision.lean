import SolverBandNodes
import SolverBandFill

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

variable (u : Atlas P h M N g q) (comp : IsCompact (locus n P))
    {x y : Fin n → ℝ} (hx : x ∈ locus n P) (hy : y ∈ locus n P)

theorem Atlas.band_nodes (sx : q.eval (onVector n h x) = 0)
    (sy : q.eval (onVector n h y) = 0) : OnBands q (u.node comp hx hy) := by
  rintro (e|⟨b,j⟩)
  · cases e
    · exact ⟨Band.cut sx,rfl,rfl⟩
    · exact ⟨Band.cut sy,rfl,rfl⟩
  · exact ⟨b.val,(u.piece comp b).indexed_edges j⟩

theorem Atlas.midpoints : OnIntervals q (u.node comp hx hy) := by
  intro a lt
  let b : Span q := ⟨a,lt⟩
  have eq : a.levels = Ioo a.lo a.hi := ite_eq_left lt
  rw [eq]
  refine ⟨mid b,mid_mem b,?_⟩
  intro z hz
  obtain ⟨j,e,p⟩ := (u.piece comp b).indexed_samples z hz
  exact ⟨.inr ⟨b,j⟩,e,p⟩

def Atlas.adjacent (i j : Nodes P h M N g q) :=
  Track.Meet (u.node comp hx hy i) (u.node comp hx hy j)

theorem Atlas.connectivity (sx : q.eval (onVector n h x) = 0)
    (sy : q.eval (onVector n h y) = 0) :
    JoinedIn (locus n P) x y ↔ SingleCut.Reach (u.adjacent comp hx hy) (.inl false) (.inl true) := by
  have : Finite (Nodes P h M N g q) := nodes_finite u.nonzero
  have away : RegularAway (locus n P) (onVector n h) q :=
    fun _ _ _ => u.regular comp _ isOpen_Ioo
  exact open_graph (i:=.inl false) (j:=.inl true) u.nonzero comp away
    (u.band_nodes comp hx hy sx sy) (u.midpoints comp hx hy)
    (Track.single_mem _ hx) (Track.single_mem _ hy)

#print axioms Atlas.connectivity

end
end Bridge.Workspace.Param
