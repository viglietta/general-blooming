import SolverTriangularCompanion

namespace Bridge.Workspace.Triangular
open FiniteDrawing.FiniteZero Finset
noncomputable section

def wrap {R : Type} (m : ℕ) (A : ℕ → ℕ → R) (i j : ℕ) : R := A (i % 2^m) (j % 2^m)

theorem Eigen.wrap_eigen {m : ℕ} {A : Mat} {r : ℝ} {v : ℕ → ℝ} (h : Eigen m A r v) :
    Eigen m (wrap m A) r v := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  exact sum_congr rfl fun j hj => by simp only [wrap,Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (mem_range.mp hj)]

variable {ι : Type} {B E : ℕ} {P Q : (ι → ℝ) → ℕ → ℝ}

def RowDegree (B : ℕ) (P : (ι → ℝ) → ℕ → ℝ) := ∀ j, Degree B (fun z => P z j)

theorem pow_deg {f : (ι → ℝ) → ℝ} (h : Degree B f) (j : ℕ) :
    Degree (j*B) (fun z => f z ^ j) := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,pow_zero]
    exact Degree.const _
  | succ j ih =>
    simp only [Nat.succ_mul,pow_succ]
    exact ih.mul h

theorem comp_deg (hp : RowDegree B P) (d : ℕ) :
    MatrixDegree B (fun z => comp d (P z)) := by
  intro i j
  have zero : Degree B (fun _ : ι → ℝ => (0 : ℝ)) := (Degree.const _).raise (Nat.zero_le _)
  by_cases lt : i+1 < d
  · by_cases eq : j = i+1
    · simpa only [comp,lt,eq,↓reduceIte] using hp d
    · simpa only [comp,lt,eq,↓reduceIte] using zero
  · by_cases eq : i+1 = d
    · by_cases use : j < d
      · simpa only [comp,eq,lt,use,↓reduceIte,lt_self_iff_false] using neg_deg (hp j)
      · simpa only [comp,eq,lt,use,↓reduceIte,lt_self_iff_false] using zero
    · simpa only [comp,lt,eq,↓reduceIte] using zero

theorem mat_deg (hp : RowDegree B P) (hq : RowDegree E Q) (m d : ℕ) :
    MatrixDegree (E*(1+B)) (fun z => mat m d E (P z) (Q z)) := by
  intro i j
  apply sum_deg (fun l z => Q z l * P z d ^ (E-l) * power m (comp d (P z)) l i j)
    (E+1)
  intro l hl
  have e := ((hq l).mul (pow_deg (hp d) (E-l))).mul ((comp_deg hp d).power_deg m l i j)
  rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt_succ hl)] at e
  simpa only [Nat.mul_add,Nat.mul_one] using e

def lifted (m d E : ℕ) (P Q : (ι → ℝ) → ℕ → ℝ) (z : ι → ℝ) : Mat :=
  wrap m (mat m d E (P z) (Q z))

def factor (B m : ℕ) := 2^m*(1+B)

theorem lifted_deg (hp : RowDegree B P) (hq : RowDegree E Q) (m d : ℕ) :
    MatrixDegree (E*(1+B)) (lifted m d E P Q) :=
  fun i j => mat_deg hp hq m d (i % 2^m) (j % 2^m)

theorem bound_deg (hp : RowDegree B P) (hq : RowDegree E Q) (m d l : ℕ)
    (hl : l ≤ 2^m) :
    Degree (factor B m * E) (fun z => char m (lifted m d E P Q z) l) := by
  apply ((lifted_deg hp hq m d).char_deg m l).raise
  exact (Nat.mul_le_mul_right _ hl).trans_eq (by unfold factor; ring)

variable {k : ℕ} {U V : (Fin k → ℝ) → ℕ → ℝ}

def IntegralRow (U : (Fin k → ℝ) → ℕ → ℝ) :=
  ∀ t : Fin k → ℕ, ∃ p : ℕ → ℤ, U (points t) = castRow p

theorem lifted_int (hu : IntegralRow U) (hv : IntegralRow V) (m d E : ℕ) :
    Integral (lifted m d E U V) := by
  intro t
  obtain ⟨p,hp⟩ := hu t
  obtain ⟨q,hq⟩ := hv t
  refine ⟨wrap m (imat m d E p q),?_⟩
  rw [lifted,hp,hq,mat_cast]
  rfl

theorem reduced_int (hu : IntegralRow U) (hv : IntegralRow V) (m d E : ℕ) :
    IntegralRow (fun z => char m (lifted m d E U V z)) := by
  intro t
  obtain ⟨A,h⟩ := lifted_int hu hv m d E t
  exact ⟨Walk.characteristic m A,funext fun j => by simp only [h,char_cast,castRow]⟩

#print axioms bound_deg
#print axioms reduced_int
end
end Bridge.Workspace.Triangular
