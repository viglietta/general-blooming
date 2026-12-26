import SolverPolyMatrixBlock
import SolverPolyDivision

namespace FiniteDrawing.FiniteZero.Thom.PolyMatrix
open Polynomial Finset
open Bridge.Workspace.Walk (RealKernel dotReal)
noncomputable section

def leftSize (D t : ℕ) := 2*D+t+1

theorem right_iff (V : Poly) (t d : ℕ) :
    V.support ⊆ range (d-t) ↔ V = 0 ∨ natDegree V+t < d := by
  constructor
  · intro h
    by_cases z : V = 0
    · exact Or.inl z
    have := mem_range.mp (h (mem_support_iff.mpr (lc_ne z)))
    exact Or.inr (by omega)
  · rintro (rfl|h)
    · simp
    · intro i hi
      have := support_le hi
      exact mem_range.mpr (by omega)

theorem left_bound {D t : ℕ} {P Q S V : Poly} (dp : natDegree P ≤ D)
    (dq : natDegree Q ≤ D) (h : Admissible P Q t S V) :
    ∃ U : Poly, S = U*P + V*Q ∧ U.support ⊆ range (leftSize D t) := by
  obtain ⟨⟨U,e⟩,ds,dv⟩ := h
  by_cases zp : P = 0
  · refine ⟨0,?_,by simp⟩
    simpa [zp] using e
  refine ⟨U,e,?_⟩
  by_cases zu : U = 0
  · simp [zu]
  have v : natDegree V ≤ D := by
    rcases dv with rfl|h
    · simp [natDegree]
    omega
  have bound : natDegree (U*P) ≤ 2*D+t := by
    apply degree_le_iff.mpr
    intro i hi
    have hs := coeff_zero_above S (i:=i) (by omega)
    rw [e,AddMonoidAlgebra.coeff_add,add_apply,
      product_above (p:=V) (q:=Q) (by omega),add_zero] at hs
    exact hs
  rw [degree_product zu zp] at bound
  exact degree_iff.mp (by omega : natDegree U ≤ 2*D+t)

theorem result_above {D t : ℕ} {P Q : Poly} (dp : natDegree P ≤ D)
    (dq : natDegree Q ≤ D) (v : ℕ → ℝ) {i : ℕ} (h : leftSize D t+D ≤ i) :
    (result (leftSize D t) (natDegree P-t) P Q v).coeff i = 0 := by
  have a : natDegree (block (leftSize D t) v) ≤ 2*D+t :=
    degree_iff.mpr (block_support (leftSize D t) v)
  have b : natDegree (rightBlock (leftSize D t) (natDegree P-t) v) ≤ D :=
    degree_iff.mpr ((block_support _ _).trans (range_mono (by omega : natDegree P-t ≤ D+1)))
  unfold leftSize at *
  rw [result,AddMonoidAlgebra.coeff_add,add_apply,product_above (q:=P) (by omega),
    product_above (q:=Q) (by omega),zero_add]

variable {D t u : ℕ} {P Q : Poly} {p q : ℕ → ℤ}
    (hp : ∀ j, (p j : ℝ) = P.coeff j) (hq : ∀ j, (q j : ℝ) = Q.coeff j)
    (dp : natDegree P ≤ D) (dq : natDegree Q ≤ D)
include hp hq dp dq

theorem admissible_of_kernel (v : ℕ → ℝ)
    (h : ∀ i < leftSize D t+D, dotReal (leftSize D t+(natDegree P-t))
      (highRows (leftSize D t) (min t u) p q i) v = 0) :
    let S := result (leftSize D t) (natDegree P-t) P Q v
    let V := rightBlock (leftSize D t) (natDegree P-t) v
    Admissible P Q t S V ∧ natDegree S ≤ u := by
  have b : natDegree (result (leftSize D t) (natDegree P-t) P Q v) ≤ min t u := by
    apply degree_le_iff.mpr
    intro i hi
    rcases lt_or_ge i (leftSize D t+D) with lt|ge
    · have e := h i lt
      rw [high_eval _ _ _ _ _ _ _ _ hp hq,ite_eq_left hi] at e
      exact e
    exact result_above dp dq v ge
  exact ⟨⟨⟨_,rfl⟩,b.trans (min_le_left _ _),(right_iff _ _ _).mp (block_support _ _)⟩,
    b.trans (min_le_right _ _)⟩

theorem kernel_of_admissible {b : ℕ} {S V : Poly} (h : Admissible P Q t S V)
    (hu : natDegree S ≤ u) (ne : S.coeff b ≠ 0) :
    RealKernel (leftSize D t+D) (leftSize D t+(natDegree P-t))
      (highRows (leftSize D t) (min t u) p q) (matrix (leftSize D t) p q b) := by
  obtain ⟨U,e,sub⟩ := left_bound dp dq h
  let I := leftSize D t
  let J := natDegree P-t
  let v (j : ℕ) := if j < I then U.coeff j else V.coeff (j-I)
  have l : block I v = U := block_eq I v U sub (fun j hj => ite_eq_left hj)
  have r : rightBlock I J v = V := by
    apply block_eq _ _ _ ((right_iff _ _ _).mpr h.2.2)
    intro j _
    simp [v]
  have value : result I J P Q v = S := by rw [result,l,r,← e]
  refine ⟨v,fun i _ => ?_,?_⟩
  · rw [high_eval I J _ v _ _ _ _ hp hq,value]
    split
    · rename_i hi
      exact coeff_zero_above S ((le_min h.2.1 hu).trans_lt hi)
    · rfl
  · rw [← matrix_eval I J v _ _ _ _ hp hq,value]
    exact ne

end
#print axioms admissible_of_kernel
#print axioms kernel_of_admissible
end FiniteDrawing.FiniteZero.Thom.PolyMatrix
