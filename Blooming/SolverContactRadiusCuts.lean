import SolverAxisAtlas
import SolverBandPin
import SolverLevelSearch

namespace Bridge.Workspace.Envelope
open Complexity FiniteDrawing.FiniteZero Thom Sweep Param LeanCanny.ETR
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n M N d : X → ℕ} {P h : X → Term}
    {p : X → Poly} {g : ∀ x, Fin (n x) → Polar.Table}

theorem cuts (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits))
    (hM : Short s M) (hN : Short s N) (hg : AxisAccess s g)
    (nz : ∀ x i, BivarNZ (M x) (N x) (g x i))
    (samp : ∀ x, Samples (P x) (h x) (M x) (N x) (g x)) (r : RootList s p d) :
    ∃ q D, RootList s q D ∧ ∀ x, Atlas (P x) (h x) (M x) (N x) (g x) (q x) ∧
      ∀ v, (p x).eval v = 0 → (q x).eval v = 0 := by
  obtain ⟨a,A,ha,hA,ra⟩ := SectionTerms.effective_cuts hn hp hh
  obtain ⟨hB,b,hb,rb⟩ := JetFamily.cuts hn hM hN hg nz
  obtain ⟨C,c,hC,hc,rc⟩ := joint_cut hn hp hh hM hN hg nz
  let f x := a x * b x * c x
  have atlas (x : X) : Atlas (P x) (h x) (M x) (N x) (g x) (f x) := by
    have parts (t) (ht : (a x*b x*c x).eval t ≠ 0) :
        (a x).eval t ≠ 0 ∧ (b x).eval t ≠ 0 ∧ (c x).eval t ≠ 0 := by
      rw [Polynomial.eval_mul,Polynomial.eval_mul] at ht
      have h' := left_ne_zero_of_mul ht
      exact ⟨left_ne_zero_of_mul h',right_ne_zero_of_mul h',right_ne_zero_of_mul ht⟩
    refine ⟨nz x,samp x,product_ne (product_ne (ra x).1 (rb x).1) (rc x).1,?_,?_,?_⟩
    · exact fun comp I op clear => (ra x).2.2.2.2 comp I op
        (fun t ht => (parts t (clear t ht)).1)
    · exact fun I op clear => (rb x).2.2 I op (fun t ht => (parts t (clear t ht)).2.1)
    · exact fun I clear => (rc x).2.2 I (fun t ht => (parts t (clear t ht)).2.2)
  refine ⟨fun x => f x * p x,_,⟨((ha.mul hb).mul hc).mul r.coeff,((hA.add hB).add hC).add r.degree,
    fun x => product_ne (atlas x).nonzero (r.nz x),?_⟩,fun x => ⟨(atlas x).extra (r.nz x),?_⟩⟩
  · intro x
    exact (degree_mul_le _ _).trans (Nat.add_le_add ((degree_mul_le _ _).trans (Nat.add_le_add
      ((degree_mul_le _ _).trans (Nat.add_le_add (ra x).2.1 (rb x).2.1)) (rc x).2.1)) (r.bound x))
  · intro v root
    rw [Polynomial.eval_mul,root,mul_zero]

#print axioms cuts
end
end Bridge.Workspace.Envelope
