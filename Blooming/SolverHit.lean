import SolverHitDefs
import SolverSeries

namespace Bridge.Workspace.Walk

variable (A : ℕ → ℕ → ℤ) (S : Finset ℕ)

def E (i j : ℕ) : Series := ⟨segment A S i j⟩
def factor (h : ℕ) : Series := 1 - E A S h h

@[simp] theorem coeff_E (i j n : ℕ) : (E A S i j).coeff n = segment A S i j n := rfl

theorem expand (i j : ℕ) :
    E A S i j = step (A i j) + ∑ k ∈ S, step (A i k) * E A S k j := by
  apply Series.ext
  intro n
  match n with
  | 0 => simp [segment]
  | 1 => simp [segment,coeff_step]
  | n+2 => simp [segment,coeff_step]

theorem expand_unique (d u v : ℕ → Series)
    (hu : ∀ i, u i = d i + ∑ k ∈ S, step (A i k) * u k)
    (hv : ∀ i, v i = d i + ∑ k ∈ S, step (A i k) * v k) (i : ℕ) : u i = v i := by
  apply Series.ext
  intro n
  induction n generalizing i with
  | zero => rw [hu i,hv i]; simp
  | succ n ih =>
    rw [hu i,hv i]
    simp only [coeff_add,coeff_sum,coeff_step_mul_succ,ih]

theorem first_hit (h i j : ℕ) (nh : h ∉ S) :
    E A (insert h S) i j = E A S i j + E A S i h * E A (insert h S) h j := by
  let t := E A (insert h S) h j
  let d (k : ℕ) := step (A k j) + step (A k h) * t
  let u (k : ℕ) := E A (insert h S) k j
  let v (k : ℕ) := E A S k j + E A S k h * t
  refine expand_unique A S d u v ?_ ?_ i
  · intro k
    dsimp only [u,d,t]
    rw [expand A (insert h S) k j,Finset.sum_insert nh,add_assoc]
  · intro k
    dsimp only [v,d]
    rw [expand A S k j,expand A S k h]
    simp only [mul_add,add_mul,Finset.sum_mul,Finset.sum_add_distrib,_root_.mul_assoc]
    ring

theorem hit (h i j : ℕ) (nh : h ∉ S) :
    factor A S h * E A (insert h S) i j =
      factor A S h * E A S i j + E A S i h * E A S h j := by
  have end_at : factor A S h * E A (insert h S) h j = E A S h j := by
    rw [factor,sub_mul,one_mul,sub_eq_iff_eq_add]
    exact first_hit A S h h j nh
  rw [first_hit A S h i j nh,mul_add,mul_left_comm (factor A S h) (E A S i h),end_at]

#print axioms expand
#print axioms first_hit
#print axioms hit
end Bridge.Workspace.Walk
