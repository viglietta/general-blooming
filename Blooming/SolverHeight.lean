import SolverIDepend
import SolverISpan
import SolverSpecialize

namespace FiniteDrawing.FiniteZero
open Set
variable {ι : Type} [Fintype ι] {D H : ℕ} {f : ι → (ι → ℝ) → ℝ}

def height (N H : ℕ) := coeffBound N (H^(N^2+N))

theorem height_eliminant (hf : ∀ i, IDegree D H (f i)) (hH : 1 ≤ H) (i : ι) :
    let N := (D+1)^Fintype.card ι
    ∃ c : Fin (N+1) → ℤ, (∃ b, c b ≠ 0) ∧
      (∀ b, (c b).natAbs ≤ height N H) ∧
      ∀ x ∈ rootLimits D f, (∑ b, (c b : ℝ) * (x i)^b.val) = 0 := by
  classical
  let N := (D+1)^Fintype.card ι
  let B := N^2+N
  let g := fun u : Fin (B+1) × (ι → Fin (D+1)) =>
    feature D f u.1.val (fun j => (u.2 j).val)
  let v (a : Fin (N^2+1)) (b : Fin (N+1)) (p : Points D f) :=
    (p.val.1⁻¹)^a.val * (p.val.2 i)^b.val
  have size : Fintype.card (Fin (B+1) × (ι → Fin (D+1))) ≤ (N^2+N+1)*N := by
    simp [B,N]
  have inc (a) (b) : Rep g (H^B) (v a b) := by
    let power := fun j => if j = i then b.val else 0
    have hb : a.val + ∑ j, power j ≤ B := by
      simp only [power,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      unfold B
      omega
    have eq : v a b = feature D f a.val power := by
      funext p
      unfold v feature
      congr 1
      rw [Finset.prod_eq_single i]
      · simp [power]
      · intro j _ ne
        simp [power,ne]
      · simp
    rw [eq]
    exact feature_rep hf hH _ _ hb
  obtain ⟨c,ne,cost,rel⟩ := dependence_bound N _ g size v inc
  obtain ⟨A,⟨b,nb⟩,eq⟩ := specialize_row (R:=roots D f) (fun _ h => h.1) i
    (fun a b => (c a b : ℝ)) (by simpa using ne) (fun p hp => rel ⟨p,hp⟩)
  exact ⟨c A,⟨b,by simpa using nb⟩,cost A,eq⟩

#print axioms height_eliminant
end FiniteDrawing.FiniteZero
