import SolverAxisJoint
import SolverJetLocal

namespace Bridge.Workspace.Param
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open Emit (ones)
open SectionTerms (locus onVector)
noncomputable section

open LeanCanny.ETR Set

def Samples {n : ℕ} (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) :=
  ∀ v, let K := fiber (locus n P) (onVector n h) v
       ∀ z ∈ K, ∃ y ∈ pathComponentIn K z, Fits M (degrees M N g) g v y

structure Atlas {n : ℕ} (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (q : Poly) : Prop where
  live : ∀ i, BivarNZ M N (g i)
  samples : Samples P h M N g
  nonzero : q ≠ 0
  regular : IsCompact (locus n P) → ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, q.eval t ≠ 0) →
    Regular (locus n P) (onVector n h) I
  consistent : ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, q.eval t ≠ 0) →
    Consistent M (degrees M N g) g I
  legal : ∀ I : Set ℝ, (∀ t ∈ I, q.eval t ≠ 0) →
    TestGap M (degrees M N g) g P h I

variable {X : Type} {s : X → Word} {n : X → ℕ} {P h : X → Term}

theorem atlas_space (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    ∃ M N D q, ∃ g : ∀ x, Fin (n x) → Polar.Table,
      Short s M ∧ Short s N ∧ Short s D ∧ PolyAccess s q ∧ AxisAccess s g ∧
      ∀ x, natDegree (q x) ≤ D x ∧ Atlas (P x) (h x) (M x) (N x) (g x) (q x) := by
  obtain ⟨M,N,hM,hN,g,hg,nz,samp⟩ := cover hn hp hh
  obtain ⟨a,A,ha,hA,ra⟩ := SectionTerms.effective_cuts hn hp hh
  obtain ⟨hB,b,hb,rb⟩ := JetFamily.cuts hn hM hN hg nz
  obtain ⟨C,c,hC,hc,rc⟩ := joint_cut hn hp hh hM hN hg nz
  refine ⟨M,N,_,fun x => a x*b x*c x,g,hM,hN,(hA.add hB).add hC,(ha.mul hb).mul hc,hg,?_⟩
  intro x
  have parts (t) (ht : (a x*b x*c x).eval t ≠ 0) :
      (a x).eval t ≠ 0 ∧ (b x).eval t ≠ 0 ∧ (c x).eval t ≠ 0 := by
    rw [Polynomial.eval_mul,Polynomial.eval_mul] at ht
    have h' := left_ne_zero_of_mul ht
    exact ⟨left_ne_zero_of_mul h',right_ne_zero_of_mul h',right_ne_zero_of_mul ht⟩
  refine ⟨(degree_mul_le _ _).trans (Nat.add_le_add
    ((degree_mul_le _ _).trans (Nat.add_le_add (ra x).2.1 (rb x).2.1)) (rc x).2.1),
    nz x,?_,product_ne (product_ne (ra x).1 (rb x).1) (rc x).1,?_,?_,?_⟩
  · intro v K z hz
    obtain ⟨y,hy,eq⟩ := samp x v z hz
    exact ⟨y,hy,trimmed.mpr eq⟩
  · exact fun comp I op clear => (ra x).2.2.2.2 comp I op
      (fun t ht => (parts t (clear t ht)).1)
  · exact fun I op clear => (rb x).2.2 I op (fun t ht => (parts t (clear t ht)).2.1)
  · exact fun I clear => (rc x).2.2 I (fun t ht => (parts t (clear t ht)).2.2)

#print axioms atlas_space
end
end Bridge.Workspace.Param
