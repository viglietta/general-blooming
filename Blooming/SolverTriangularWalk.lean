import SolverWalkQuery
import SolverBoxed

namespace Bridge.Workspace.Triangular
open FiniteDrawing.FiniteZero Finset
noncomputable section

abbrev Mat := ℕ → ℕ → ℝ

def power (m : ℕ) (A : Mat) : ℕ → Mat
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => ∑ t ∈ range (2^m), power m A n i t * A t j

def visit (A : Mat) (h i j : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => A i j
  | n+2 => ∑ k ∈ range h, A i k * visit A h k j (n+1)

def step (A : Mat) (h j : ℕ) : ℝ :=
  (if j = 0 then 1 else 0) - visit A h h h j

def series (A : Mat) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | h+1, j => ∑ i ∈ range (j+1), series A h i * step A h (j-i)

def char (m : ℕ) (A : Mat) (j : ℕ) := series A (2^m) j

theorem char_zero (m : ℕ) (A : Mat) : char m A 0 = 1 := by
  have h (t : ℕ) : series A t 0 = 1 := by
    induction t with
    | zero => simp [series]
    | succ t ih => simp [series,ih,step,visit]
  exact h _

def castMat (B : ℕ → ℕ → ℤ) : Mat := fun i j => (B i j : ℝ)

theorem power_cast (m : ℕ) (B : ℕ → ℕ → ℤ) (n i j : ℕ) :
    power m (castMat B) n i j = (Walk.pow m B n i j : ℝ) := by
  induction n generalizing j with
  | zero => by_cases e : i = j <;> simp [power,Walk.pow,e]
  | succ n ih =>
    rw [power,Walk.pow,Walk.mul,Int.cast_sum]
    exact sum_congr rfl fun t _ => by rw [ih,Int.cast_mul]; rfl

theorem visit_cast (B : ℕ → ℕ → ℤ) (h i j n : ℕ) :
    visit (castMat B) h i j n = (Walk.segment B (range h) i j n : ℝ) := by
  match n with
  | 0 => simp [visit,Walk.segment]
  | 1 => rfl
  | n+2 =>
    rw [visit,Walk.segment,Int.cast_sum]
    exact sum_congr rfl fun k _ => by rw [visit_cast B h k j (n+1),Int.cast_mul]; rfl

theorem step_cast (B : ℕ → ℕ → ℤ) (h i : ℕ) :
    step (castMat B) h i = ((Walk.factor B (range h) h).coeff i : ℝ) := by
  by_cases eq : i = 0 <;> simp [step,visit_cast,Walk.factor,eq]

theorem char_cast (m : ℕ) (B : ℕ → ℕ → ℤ) (j : ℕ) :
    char m (castMat B) j = (Walk.characteristic m B j : ℝ) := by
  have h (n j : ℕ) : series (castMat B) n j =
      (Walk.coeffs (fun t => (Walk.factor B (range t) t).coeff) n j : ℝ) := by
    induction n generalizing j with
    | zero => by_cases e : j = 0 <;> simp [e,series,Walk.coeffs]
    | succ n ih =>
      rw [series,Walk.coeffs,Int.cast_sum]
      exact sum_congr rfl fun i _ => by rw [ih,step_cast,Int.cast_mul]
  rw [char,Walk.characteristic,Walk.den_coeffs,h]

variable {ι : Type} {D : ℕ} {A : (ι → ℝ) → Mat}

theorem sum_deg {N : ℕ} (F : ℕ → (ι → ℝ) → ℝ) (n : ℕ)
    (h : ∀ j < n, Degree N (F j)) :
    Degree N (fun z => ∑ j ∈ range n, F j z) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact (Degree.const _).raise (Nat.zero_le _)
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).add (h n (Nat.lt_succ_self n))

theorem neg_deg {F : (ι → ℝ) → ℝ} (h : Degree D F) : Degree D (fun z => -F z) := by
  simpa using h.mul (Degree.const (-1))

def MatrixDegree (D : ℕ) (A : (ι → ℝ) → Mat) : Prop :=
  ∀ i j, Degree D (fun z => A z i j)

namespace MatrixDegree
variable (ha : MatrixDegree D A)
include ha

theorem power_deg (m n i j : ℕ) :
    Degree (n*D) (fun z => power m (A z) n i j) := by
  induction n generalizing j with
  | zero =>
    simp only [power,Nat.zero_mul]
    exact Degree.const _
  | succ n ih =>
    simp only [power,Nat.succ_mul]
    exact Box.sum (fun t z => power m (A z) n i t * A z t j)
      (fun t => (ih t).mul (ha t j)) _

theorem visit_deg (h i j n : ℕ) :
    Degree (n*D) (fun z => visit (A z) h i j n) := by
  match n with
  | 0 => simpa only [visit,Nat.zero_mul] using
      (Degree.const (ι:=ι) 0)
  | 1 => simpa only [visit,Nat.one_mul] using ha i j
  | n+2 =>
    rw [Nat.succ_mul,Nat.add_comm]
    simp only [visit]
    exact Box.sum (fun k z => A z i k * visit (A z) h k j (n+1))
      (fun k => (ha i k).mul (visit_deg h k j (n+1))) _

theorem step_deg (h i : ℕ) :
    Degree (i*D) (fun z => step (A z) h i) := by
  simp only [step,sub_eq_add_neg]
  exact ((Degree.const _).raise (Nat.zero_le _)).add (neg_deg (ha.visit_deg h h h i))

theorem series_deg (h j : ℕ) :
    Degree (j*D) (fun z => series (A z) h j) := by
  induction h generalizing j with
  | zero =>
    simp only [series]
    exact (Degree.const _).raise (Nat.zero_le _)
  | succ h ih =>
    simp only [series]
    apply sum_deg (fun i z => series (A z) h i * step (A z) h (j-i))
    intro i hi
    have u := (ih i).mul (ha.step_deg h (j-i))
    rwa [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ hi)] at u

theorem char_deg (m j : ℕ) :
    Degree (j*D) (fun z => char m (A z) j) := ha.series_deg _ _

end MatrixDegree
#print axioms char_cast
#print axioms MatrixDegree.char_deg
end
end Bridge.Workspace.Triangular
