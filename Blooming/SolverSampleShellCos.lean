import SolverSampleShellGauge
import SolverFanBallVertex
import SolverFanTolerance

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

open TriangleTree.Blade.Joint.Error (Close norm_coords)
variable {n : ℕ} {C : Profile n μ}

theorem span_sq (h : Close P R) (k : Close Q R) : sqDist P Q ≤ (R+R)^2 := by
  have v := (h.sub k).bound
  rw [norm_coords] at v
  exact v

def Sized (C : Profile n μ) (R : ℝ) := ∀ i, Close (Block.mark C i 0 0) R

theorem span (h : Sized C R) (i j : Fin (n+1)) (v : x = 0 ∨ x = 1) :
    let A := C.A.edge i x 0
    let B := C.A.edge j 0 0
    (A.1-B.1)^2 + (A.2.1-B.2.1)^2 ≤ (R+R)^2 := by
  have g : Close (Block.mark C i x 0) R := by
    rcases v with rfl|rfl
    · exact h i
    rw [← Casing.next_mark C i (show (0:ℝ) ∈ UnitRange from ⟨le_rfl,zero_le_one⟩)]
    exact h _
  have b := span_sq g (h j)
  rw [Block.mark,Block.mark,Block.physical,Block.physical,C.E.rigid] at b
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans b

theorem bilinear {L H : Side} {P Q : Point}
    (a : 0 < μ) (b : (P.1-Q.1)^2 + (P.2.1-Q.2.1)^2 ≤ (R+R)^2)
    (l : L.slack P.1 P.2.1 0 = 0) (m : μ ≤ H.slack P.1 P.2.1 0)
    (k : 0 ≤ L.slack Q.1 Q.2.1 0) (w : H.slack Q.1 Q.2.1 0 = 0) :
    angle μ R ≤ 1-cosine L H := by
  have u : μ ≤ (L.a-H.a)*(P.1-Q.1) + (L.b-H.b)*(P.2.1-Q.2.1) := by
    unfold Side.slack at l m k w
    linarith only [l,m,k,w]
  have e : (L.a-H.a)^2+(L.b-H.b)^2 = 2*(1-cosine L H) := by
    unfold cosine
    linear_combination L.unit + H.unit
  have f : μ^2 ≤ ((L.a-H.a)^2+(L.b-H.b)^2) * ((P.1-Q.1)^2+(P.2.1-Q.2.1)^2) := by
    linarith only [pow_le_pow_left₀ a.le u 2,
      sq_nonneg ((L.a-H.a)*(P.2.1-Q.2.1)-(L.b-H.b)*(P.1-Q.1))]
  have v : 0 ≤ (L.a-H.a)^2+(L.b-H.b)^2 := by positivity
  have s := f.trans (mul_le_mul_of_nonneg_left b v)
  rw [e] at s v
  rw [angle,div_le_iff₀ (by positivity)]
  linarith only [s,mul_nonneg v (sq_nonneg μ)]

theorem angle_min (h : Sized C R) {i j : Fin (n+1)} (z : i ≠ j) :
    angle μ R ≤ 1-cosine (C.K i) (C.K j) := by
  have zero : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have q := C.A.edge_on C.F j zero zero
  by_cases t : C.A.left i = j
  · have e : C.A.right i ≠ j := fun u => C.A.distinct i (t.trans u.symm)
    refine bilinear (P:=C.A.edge i 1 0) (Q:=C.A.edge j 0 0)
      C.F.small.1 (span h i j (.inr rfl)) ?_ ?_ (q.1.2 i) q.2
    · exact (C.A.edge_on C.F i (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) zero).2
    simpa [Corners.edge,Corner.X,Corner.Y] using (C.A.r i).margin j z e
  refine bilinear (P:=C.A.edge i 0 0) (Q:=C.A.edge j 0 0)
    C.F.small.1 (span h i j (.inl rfl)) (C.A.edge_on C.F i zero zero).2 ?_ (q.1.2 i) q.2
  simpa [Corners.edge,Corner.X,Corner.Y] using (C.A.l i).margin j z t

#print axioms angle_min
end Gauge
end TriangleTree.Book.Jacket
