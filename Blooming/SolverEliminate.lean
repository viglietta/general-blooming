import SolverQSpan
import SolverDepend
import SolverSpecialize
import SolverQGradient

namespace FiniteDrawing.FiniteZero
open Set
variable {ι : Type} [Fintype ι] {D : ℕ} {f : ι → (ι → ℝ) → ℝ}

theorem coordinate_relation (hf : ∀ i, QDegree D (f i)) (i : ι) :
    let N := (D+1)^Fintype.card ι
    ∃ c : Fin (N^2+1) → Fin (N+1) → ℚ, (∃ a b, c a b ≠ 0) ∧
      ∀ p ∈ roots D f, (∑ a, ∑ b, (c a b : ℝ) * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) = 0 := by
  classical
  let N := (D+1)^Fintype.card ι
  let B := N^2+N
  let g := fun u : Fin (B+1) × (ι → Fin (D+1)) =>
    feature D f u.1.val (fun j => (u.2 j).val)
  let v (a : Fin (N^2+1)) (b : Fin (N+1)) (p : Points D f) :=
    (p.val.1⁻¹)^a.val * (p.val.2 i)^b.val
  have size : Fintype.card (Fin (B+1) × (ι → Fin (D+1))) ≤ (N^2+N+1)*N := by
    simp [B,N]
  have inc (a) (b) : v a b ∈ Submodule.span ℚ (range g) := by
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
    exact feature_span hf _ _ hb
  obtain ⟨c,ne,rel⟩ := depend N g size v inc
  exact ⟨c,ne,fun p hp => rel ⟨p,hp⟩⟩

theorem coordinate_eliminant (hf : ∀ i, QDegree D (f i)) (i : ι) :
    ∃ g : Fin ((D+1)^Fintype.card ι+1) → ℚ, (∃ b, g b ≠ 0) ∧
      ∀ x ∈ rootLimits D f, (∑ b, (g b : ℝ) * (x i)^b.val) = 0 := by
  obtain ⟨c,ne,eq⟩ := coordinate_relation hf i
  exact specialize (R:=roots D f) (fun _ h => h.1) i c ne eq

namespace Reciprocal
open Signs LeanCanny.ETR
theorem sample_eliminant (n : ℕ) (f : Formula) (i : Index n f) :
    ∃ g : Fin ((2*limit f+1)^(n+(tests f).length)+1) → ℚ, (∃ b, g b ≠ 0) ∧
      ∀ z ∈ sampleSet n f, (∑ b, (g b : ℝ) * (z i)^b.val) = 0 := by
  have h := coordinate_eliminant (right_rational n f) i
  have card : Fintype.card (Index n f) = n + (tests f).length := by simp [Index]
  rw [← card]
  obtain ⟨g,ne,eq⟩ := h
  exact ⟨g,ne,fun z hz => eq z hz.2⟩

#print axioms coordinate_relation
#print axioms coordinate_eliminant
#print axioms sample_eliminant
end Reciprocal
end FiniteDrawing.FiniteZero
