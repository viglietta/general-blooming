import SolverRealKernel

namespace Bridge.Workspace
open Complexity Finset
variable {X : Type} {s : X → Word} {rows n : X → ℕ} {A : X → ℕ → ℕ → ℤ}
    {B v : X → ℕ → ℤ}

theorem IntFamily.dot (hb : IntFamily s B) (hv : IntFamily s v) (hn : Short s n) :
    ExactInt s (fun x => ∑ i ∈ range (n x), B x i * v x i) :=
  IntFamily.sum (f:=fun x i => B x i * v x i)
    (fun {_ _} y {_} hy hi => (hb y hy hi).mul (hv y hy hi)) hn

namespace Walk

theorem Entries.real_witness (ha : Entries s A) (hb : IntFamily s B)
    (hr : Short s rows) (hn : Short s n) :
    ∃ v : X → ℕ → ℤ, IntFamily s v ∧ ∀ x,
      (∀ i < rows x, (∑ j ∈ range (n x), A x i j * v x j) = 0) ∧
      (RealKernel (rows x) (n x) (A x) (B x) ↔ (∑ i ∈ range (n x), B x i * v x i) ≠ 0) := by
  obtain ⟨m,hm,bd⟩ := hn.indexWidth
  let T := fun x => truncateCols (A x) (n x)
  have t : Entries s T := by
    intro Y u x i j hx hi hj
    apply (ExactInt.cond (hj.lt_bit (hn.lift x hx)) (ha x hx hi hj) (ExactInt.const u 0)).change
    intro y
    simp [T,truncateCols]
  let K := fun x => kernelMatrix (m x) (rows x) (T x)
  have k : Entries s K := t.kernel hm hr
  have p : IntFamily s (fun x => probe (m x) (rows x) (n x) (A x) (B x)) := by
    intro Y u x j hx hj
    have col : IntFamily u (fun y i => K (x y) i (j y)) := by
      intro Z w y i hy hi
      exact k (x ∘ y) (hx.lift y hy) hi (hj.lift y hy)
    exact IntFamily.dot (hb.lift x hx) col (hn.lift x hx)
  have pick := p.last ((Short.two_pow hm).sub (Short.const s 1))
  refine ⟨fun x => kernelWitness (m x) (rows x) (n x) (A x) (B x),?_,
    fun x => ⟨witness_kernel _ _ _ _ _ (bd x).le,witness_iff _ _ _ _ _ (bd x).le⟩⟩
  intro Y u x i hx hi
  exact k x hx hi (pick.lift x hx)

open scoped Classical in
theorem Entries.real_kernel (ha : Entries s A) (hb : IntFamily s B)
    (hr : Short s rows) (hn : Short s n) :
    Space s (fun x => [decide (RealKernel (rows x) (n x) (A x) (B x))]) := by
  obtain ⟨v,hv,h⟩ := ha.real_witness hb hr hn
  have q := hb.dot hv hn
  apply ((ExactInt.const s 0).lt_bit (q.mul q)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,(h x).2]
  exact mul_self_pos

#print axioms Entries.real_witness
#print axioms Entries.real_kernel
end Walk
end Bridge.Workspace
