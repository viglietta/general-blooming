import SolverBandDecision

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep LeanCanny.ETR Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

open Complexity
open Emit (ones)

theorem Atlas.extra (u : Atlas P h M N g q) {r : Poly} (ne : r ≠ 0) :
    Atlas P h M N g (q*r) := by
  have imp (I : Set ℝ) (c : ∀ v ∈ I, (q*r).eval v ≠ 0) : ∀ v ∈ I, q.eval v ≠ 0 := by
    intro v hv
    have l := c v hv
    rw [Polynomial.eval_mul] at l
    exact left_ne_zero_of_mul l
  exact ⟨u.live,u.samples,product_ne u.nonzero ne,
    fun comp I op clear => u.regular comp I op (imp _ clear),
    fun I op clear => u.consistent I op (imp _ clear),
    fun I clear => u.legal I (imp _ clear)⟩

theorem pinned {X : Type} {s : X → Word} {k L : X → ℕ} {f t : X → Term}
    {r : X → Poly}
    (hk : Space s (fun x => ones (k x))) (hf : Space s (fun x => (f x).toData.toBits))
    (ht : Space s (fun x => (t x).toData.toBits))
    (hL : Short s L) (hr : PolyAccess s r)
    (ne : ∀ x, r x ≠ 0) (dl : ∀ x, natDegree (r x) ≤ L x) :
    ∃ M N D q, ∃ g : ∀ x, Fin (k x) → Polar.Table,
      Short s M ∧ Short s N ∧ Short s D ∧ PolyAccess s q ∧ AxisAccess s g ∧
      ∀ x, natDegree (q x) ≤ D x ∧ Atlas (f x) (t x) (M x) (N x) (g x) (q x) ∧
        ∀ v, (r x).eval v = 0 → (q x).eval v = 0 := by
  obtain ⟨m,o,d,p,c,hm,ho,hd,hp,hc,w⟩ := atlas_space hk hf ht
  refine ⟨m,o,_,_,c,hm,ho,hd.add hL,hp.mul hr,hc,fun x => ⟨?_,(w x).2.extra (ne x),?_⟩⟩
  · exact (degree_mul_le _ _).trans (Nat.add_le_add (w x).1 (dl x))
  · intro v hv
    simp [Polynomial.eval_mul,hv]

#print axioms pinned

end
end Bridge.Workspace.Param
