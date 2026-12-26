import SolverRelayPorts

namespace FiniteDrawing.FiniteZero.Thom.Branch
open Set Filter Topology
noncomputable section
variable {d : ℕ} {f : ℝ → ℕ → ℝ} {I : Set ℝ} {a : ℝ} {z : ℝ → ℝ}

theorem Stable.along (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (c : ContinuousOn z I) (root : ∀ t ∈ I, value d (f t) (z t) = 0) :
    EqOn z (transport d f a (z a)) I := by
  let s t := signature d (f t) (z t)
  have constant (v) (hv : v ∈ I) : ∀ᶠ t in 𝓝 v, s t = s v := by
    have e : ContinuousAt (fun t => (t,z t)) v :=
      continuousAt_id.prodMk_nhds (c.continuousAt (h.op.mem_nhds hv))
    filter_upwards [h.op.mem_nhds hv,e.eventually (h.keep_signature hv (z v))]
      with t ht eq
    exact eq (root _ ht)
  let A := {t ∈ I | s t = s a}
  let B := {t ∈ I | s t ≠ s a}
  have oa : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [h.op.mem_nhds ht.1,constant t ht.1] with v hv eq
    exact ⟨hv,eq.trans ht.2⟩
  have ob : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [h.op.mem_nhds ht.1,constant t ht.1] with v hv eq
    exact ⟨hv,fun e => ht.2 (eq.symm.trans e)⟩
  have dis : Disjoint A B := disjoint_left.mpr fun _ p q => q.2 p.2
  have sub : I ⊆ A ∪ B := fun t ht =>
    (Classical.em (s t = s a)).elim (fun p => .inl ⟨ht,p⟩) (fun p => .inr ⟨ht,p⟩)
  have all := conn.subset_left_of_subset_union oa ob dis sub ⟨a,ha,ha,rfl⟩
  intro t ht
  exact (chooseRoot_eq (h.lead t ht) (root t ht) (all ht).2).symm

#print axioms Stable.along
end
end FiniteDrawing.FiniteZero.Thom.Branch
