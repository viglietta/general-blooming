import SolverSampleShellFits

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Polygon
variable {n m : ℕ} (A : Polygon n) (C : Polygon m)
    (i : Fin (n+1)) (j : Fin (m+1))

def adj {n : ℕ} (i : Fin (n+1)) (far : Bool) := if far then i+1 else i-1

theorem fits_adj (f : A.Fits μ) (far : Bool) :
    μ ≤ |(A.normal i 0).det (A.normal (adj i far) 0)| := by
  cases far
  · exact f.inward (fun _ => 0) i
  exact f.outward (fun _ => 0) i

include A in
theorem adj_inj : Function.Injective (adj i) := by
  intro a b e
  have w := A.separate i
  cases a <;> cases b <;> simp [adj] at e ⊢
  · exact w e
  exact w e.symm

include A in
theorem adj_other (far : Bool) : i ≠ adj i far := by
  cases far
  · exact (A.prior i).symm
  exact A.next i

def route (b rev : Bool) (μ φ : ℝ) (far : Bool) :=
  sign b * transmitted μ φ (A.normal i 0) (A.normal (adj i (xor rev far)) 0)
    (C.normal j 0) (C.normal (adj j far) 0)

theorem route_range (f : A.Fits μ) (g : C.Fits μ)
    (h : Aperture μ φ) (b rev far : Bool) :
    μ^10*μ/3 < sign b * route A C i j b rev μ φ far ∧
      |route A C i j b rev μ φ far| ≤ 3*μ^10/μ := by
  have z := (transmit h (fits_adj A i f (xor rev far)) (fits_adj C j g far)).2.2.2

  have l := f.small.1
  have p := (show 0 < μ^10*μ/3 by positivity).trans z.1
  have e : |sign b| = 1 := by cases b <;> norm_num [sign]
  unfold route
  rw [← mul_assoc,sign_sq,one_mul,abs_mul,e,one_mul,abs_of_pos p]
  exact ⟨z.1,z.2.le⟩

theorem send (f : A.Fits μ) (g : C.Fits μ) (h : Aperture μ φ) (b rev far : Bool)
    (s : Fin (n+1) → ℝ) (t : Fin (m+1) → ℝ)
    (x : s i = -sign b * offset μ φ) (y : t j = -sign b * offset μ φ)
    (p : s (adj i (xor rev far)) = sign b * μ^10)
    (q : t (adj j far) = route A C i j b rev μ φ far) :
    ∃ a > 0, Travel (A.sides s i) (A.sides s (adj i (xor rev far))) b (offset μ φ) a ∧
      Travel (C.sides t j) (C.sides t (adj j far)) b (offset μ φ) a := by
  apply transfer h _ _ x y p q
  · exact fits_adj A i f _
  exact fits_adj C j g _

#print axioms route_range
#print axioms send
end Polygon
end TriangleTree.Book.Jacket
