import SolverAxisSingle
import SolverScaleAxesSpace

namespace Bridge.Workspace.ScaleFamily
open FiniteDrawing.FiniteZero.Thom Finset
open Param (Bivariate BivarNZ)
noncomputable section

def marker (M : ℕ) (g : Polar.Table) (b : ℕ) := g b (lastNZ (g b) M)
def d (M N : ℕ) (g : Polar.Table) := lastNZ (marker M g) N
def coeff (M : ℕ) (g : Polar.Table) (b : ℕ) := fromCoeffs M (g b)
def lead (M N : ℕ) (g : Polar.Table) := coeff M g (d M N g)
def scalar (C : ℤ) := fromCoeffs 0 (fun _ => C)

variable {M N n D : ℕ} {C : ℤ} {g : Polar.Table}

theorem d_le (M N : ℕ) (g : Polar.Table) : d M N g ≤ N := lastNZ_le _ _

theorem d_max {b u : ℕ} (hb : b ≤ N) (hu : u ≤ M) (ne : g b u ≠ 0) :
    b ≤ d M N g :=
  lastNZ_max (marker M g) N b hb (lastNZ_exists _ _ ⟨u,hu,ne⟩)

theorem d_live (nz : BivarNZ M N g) : ∃ u ≤ M, g (d M N g) u ≠ 0 := by
  obtain ⟨b,hb,u,hu,ne⟩ := nz
  exact ⟨_,lastNZ_le _ _,lastNZ_exists (marker M g) N
    ⟨b,hb,lastNZ_exists _ _ ⟨u,hu,ne⟩⟩⟩

theorem lead_ne (nz : BivarNZ M N g) : lead M N g ≠ 0 := fromCoeffs_ne (d_live nz)

theorem scalar_eval (C : ℤ) (t : ℝ) : (scalar C).eval t = C := by
  simp [scalar,fromCoeffs_value,value]

theorem trim (M N : ℕ) (g : Polar.Table) (t v : ℝ) :
    (∑ b ∈ range (d M N g + 1), (coeff M g b).eval t * v ^ b) = Bivariate M N g t v := by
  simp only [Bivariate,Extremum.twoValue,coeff,fromCoeffs_value,value]
  apply sum_subset (range_mono (Nat.succ_le_succ (d_le M N g)))
  intro b hb out
  have lt := le_of_not_gt (mt mem_range.mpr out)
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro j hj
  have z : g b j = 0 := by
    by_contra ne
    have le := d_max (Nat.le_of_lt_succ (mem_range.mp hb)) (Nat.le_of_lt_succ (mem_range.mp hj)) ne
    omega
  rw [z,Int.cast_zero,zero_mul]

variable {G : Fin n → Polar.Table}

def A (M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) : Poly :=
  scalar C * ∏ i, lead M N (G i)

def R (M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) (i : Fin n) : Poly :=
  scalar C * ∏ j, if j = i then 1 else lead M N (G j)

theorem split (M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) (i : Fin n) :
    A M N C G = R M N C G i * lead M N (G i) := by
  have e : (∏ j, if j = i then (1 : Poly) else lead M N (G j)) =
      ∏ j ∈ univ.erase i, lead M N (G j) := by
    rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [A,R,e,mul_assoc,prod_erase_mul _ _ (mem_univ i)]

theorem A_ne (pos : 0 < C) (nz : ∀ i, BivarNZ M N (G i)) : A M N C G ≠ 0 := by
  apply product_ne (fromCoeffs_ne ⟨0,le_rfl,pos.ne'⟩)
  exact prod_induction _ (fun a => a ≠ (0 : Poly)) (fun _ _ => product_ne)
    one_ne_zero (fun i _ => lead_ne (nz i))

theorem R_ne (pos : 0 < C) (nz : ∀ i, BivarNZ M N (G i)) (i : Fin n) : R M N C G i ≠ 0 := by
  intro e
  apply A_ne pos nz
  rw [split M N C G i,e,zero_mul]

theorem scalar_product_degree (C : ℤ) (p : Fin n → Poly) (hp : ∀ i, natDegree (p i) ≤ M) :
    natDegree (scalar C * ∏ i, p i) ≤ n*M := by
  have prod := prod_degree (Companion.extend p) n M (fun i _ => Companion.degree_extend hp i)
  rw [← Fin.prod_univ_eq_prod_range] at prod
  simp only [Companion.extend,dite_eq_left (Fin.isLt _),Fin.eta] at prod
  exact (degree_mul_le _ _).trans (by
    have h : natDegree (scalar C) ≤ 0 := fromCoeffs_degree _ _
    omega)

theorem A_degree (M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) :
    natDegree (A M N C G) ≤ n*M :=
  scalar_product_degree C _ (fun _ => fromCoeffs_degree _ _)

theorem R_degree (M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) (i : Fin n) :
    natDegree (R M N C G i) ≤ n*M := by
  apply scalar_product_degree
  intro j
  split
  · apply degree_le_iff.mpr
    intro b hb
    simp [Polynomial.coeff_one,show b ≠ 0 by omega]
  · exact fromCoeffs_degree _ _

def rows (D M N : ℕ) (C : ℤ) (G : Fin n → Polar.Table) (i : Fin n) : Polar.Table :=
  ScaleAxes.row D (d M N (G i)) (coeff M (G i)) (R M N C G i) (A M N C G)

def bound (n D M : ℕ) : ℕ := ScaleAxes.bound D M (n*M)

end
#print axioms trim
#print axioms A_ne
#print axioms R_degree
end Bridge.Workspace.ScaleFamily
