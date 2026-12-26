import SolverSampleShellFits

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Polygon
variable {n : ℕ} {A : Polygon n} (f : A.Fits μ) (s : Fin (n+1) → ℝ)

def earlier (i : Fin (n+1)) : Corner (A.sides s) μ i (i-1) where
  x := (A.p i).1
  y := (A.p i).2
  different := (A.prior i).symm
  angle := f.inward s i
  first := A.at_start i _
  second := by
    have e := A.at_end (i-1) (s (i-1))
    rw [sub_add_cancel] at e
    exact e
  margin j h e := f.spare s j i h (fun r => e (sub_eq_iff_eq_add.mpr r))

def later (i : Fin (n+1)) : Corner (A.sides s) μ i (i+1) where
  x := (A.p (i+1)).1
  y := (A.p (i+1)).2
  different := A.next i
  angle := f.outward s i
  first := A.at_end i _
  second := A.at_start (i+1) _
  margin j h e := f.spare s j (i+1) e (fun r => h (add_right_cancel r))

def ends : Corners (A.sides s) μ where
  left i := i-1
  right i := i+1
  l := earlier f s
  r := later f s
  distinct := A.separate

def Bounded (μ : ℝ) (s : Fin (n+1) → ℝ) := ∀ i, |s i| ≤ 3*μ^10/μ

def build (h : Bounded μ s) (E : Placement) : Profile n μ where
  K := A.sides s
  F := ⟨f.small,h,fun i => ⟨_,_,A.separate i,⟨earlier f s i⟩,⟨later f s i⟩⟩⟩

  A := ends f s
  left _ := rfl
  right _ := rfl
  E := E

theorem front (h : Bounded μ s) (E : Placement) (i : Fin (n+1)) (u : ℝ) :
    (build f s h E).A.edge i u 0 =
      mix3 ((A.p i).1,(A.p i).2,0) ((A.p (i+1)).1,(A.p (i+1)).2,0) u := by
  simp [build,ends,Corners.edge,Corner.X,Corner.Y,earlier,later,mix3]

theorem exchange (I H : Side) : I.dx H = H.dx I ∧ I.dy H = H.dy I := by
  unfold Side.dx Side.dy Side.det
  rw [show H.shift * I.b - H.b * I.shift = -(I.shift * H.b - I.b * H.shift) by ring,
    show H.a * I.shift - H.shift * I.a = -(I.a * H.shift - I.shift * H.a) by ring,
    show H.a * I.b - H.b * I.a = -(I.a * H.b - I.b * H.a) by ring,
    neg_div_neg_eq,neg_div_neg_eq]
  exact ⟨rfl,rfl⟩

theorem endpoint_order (h : Bounded μ s) (E : Placement) (i : Fin (n+1)) (p : ℝ) :
    (build f s h E).A.edge i 1 p = (build f s h E).A.edge (i+1) 0 p := by
  let q := exchange (A.sides s (i+1)) (A.sides s i)
  simp [build,ends,Corners.edge,Corner.X,Corner.Y,earlier,later,q.1,q.2]

#print axioms build
#print axioms endpoint_order
end Polygon
end TriangleTree.Book.Jacket
