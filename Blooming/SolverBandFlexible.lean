import SolverBandFlexibleStable

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

namespace Flexible

abbrev Nodes (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (v : Span q → ℝ) :=
  Bool ⊕ ((b : Span q) × usedTags P h M N g (v b))

variable (v : Span q → ℝ) (hv : ∀ b, v b ∈ Ioo b.val.lo b.val.hi)
    (u : Atlas P h M N g q) (comp : IsCompact (locus n P))
    {x y : Fin n → ℝ} (hx : x ∈ locus n P) (hy : y ∈ locus n P)

include hv u comp in
theorem piece (b : Span q) : Interval P h M N g b.val.lo b.val.hi (v b) :=
  u.interval comp b.val.clear (hv b)

def node : Nodes P h M N g v → Track (locus n P) (onVector n h)
  | .inl false => Track.single _ hx
  | .inl true => Track.single _ hy
  | .inr ⟨b,j⟩ => (piece v hv u comp b).byIndex j

def adjacent (i j : Nodes P h M N g v) :=
  Track.Meet (node v hv u comp hx hy i) (node v hv u comp hx hy j)

def shift : Nodes P h M N g v ≃ Param.Nodes P h M N g q where
  toFun
    | .inl b => .inl b
    | .inr ⟨b,j⟩ => .inr ⟨b,⟨j.val,(u.usedTags_eq comp b (hv b)) ▸ j.property⟩⟩
  invFun
    | .inl b => .inl b
    | .inr ⟨b,j⟩ => .inr ⟨b,⟨j.val,(u.usedTags_eq comp b (hv b)).symm ▸ j.property⟩⟩
  left_inv := by rintro (_|⟨_,_⟩) <;> rfl
  right_inv := by rintro (_|⟨_,_⟩) <;> rfl

theorem node_eq (i : Nodes P h M N g v) :
    node v hv u comp hx hy i = u.node comp hx hy (shift v hv u comp i) := by
  rcases i with e | ⟨b,j⟩
  · cases e <;> rfl
  · let k : usedTags P h M N g (mid b) := ⟨j.val,(u.usedTags_eq comp b (hv b)) ▸ j.property⟩
    exact (piece v hv u comp b).byIndex_eq (u.piece comp b) (j:=j) (k:=k) rfl

theorem connectivity (sx : q.eval (onVector n h x) = 0) (sy : q.eval (onVector n h y) = 0) :
    JoinedIn (locus n P) x y ↔
      SingleCut.Reach (adjacent v hv u comp hx hy) (.inl false) (.inl true) := by
  have : Finite (Nodes P h M N g v) := by
    have : Finite (Param.Nodes P h M N g q) := nodes_finite u.nonzero
    exact Finite.of_injective _ (shift v hv u comp).injective
  have onB : OnBands q (node v hv u comp hx hy) := by
    intro i
    rw [node_eq]
    exact u.band_nodes comp hx hy sx sy _
  have onI : OnIntervals q (node v hv u comp hx hy) := by
    intro a lt
    let b : Span q := ⟨a,lt⟩
    have eq : a.levels = Ioo a.lo a.hi := ite_eq_left lt
    rw [eq]
    refine ⟨v b,hv b,?_⟩
    intro z hz
    obtain ⟨j,e,p⟩ := (piece v hv u comp b).indexed_samples z hz
    exact ⟨.inr ⟨b,j⟩,e,p⟩
  exact open_graph (i:=.inl false) (j:=.inl true) u.nonzero comp
    (fun _ _ _ => u.regular comp _ isOpen_Ioo) onB onI
    (Track.single_mem _ hx) (Track.single_mem _ hy)

end Flexible
end
#print axioms Flexible.connectivity
end Bridge.Workspace.Param
