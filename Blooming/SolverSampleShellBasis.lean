import SolverSampleShellSigned
import SolverSampleShellInterface
import PolygonOrthoBasis

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Basis
open SaddlePolygon.Ortho
variable {n : ℕ} (A : Polygon n) (i : Fin (n+1)) (F : SaddleKin.Frame)
    (E : Placement) (b : Bool)

def view (P : Point) := F.basis (E.f P)

theorem rigid (P Q : Point) : sqDist (view F E P) (view F E Q) = sqDist P Q := by
  rw [view,view,SaddleKin.Frame.rigid,E.rigid]

def flat (p : XY) : Point := (p.1,p.2,0)

variable (e : ∀ P, (view F E P).2.1 = sign b * P.2.2)

theorem square_eq {x y z : ℝ} (h : x^2+y^2+z^2 = y^2) : x = 0 :=
  sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg z,sq_nonneg x])

include e in
theorem first (P : Point) : (view F E P).1 = (view F E (flat (P.1,P.2.1))).1 := by
  have h := rigid F E P (flat (P.1,P.2.1))
  have g : sign b ^ 2 = 1 := by rw [sq,sign_sq]
  simp only [sqDist,e,flat,mul_zero,sub_zero,mul_pow,g,one_mul,
    sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  exact sub_eq_zero.mp (square_eq h)

def chart : Iso where
  f p := ((view F E (flat p)).1,(view F E (flat p)).2.2)
  affine p q u := by
    rw [show flat (mix p q u) = mix3 (flat p) (flat q) u by simp [mix,mix3,flat]]
    simp only [view,E.affine,basis_mix]
    rfl
  metric p q := by
    have h := rigid F E (flat p) (flat q)
    simp only [sqDist,e,flat,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    exact h

include e in
theorem section_read
    (u : (view F E (flat (A.p i))).1 = 0)
    (v : (view F E (flat (A.p (i+1)))).1 = 0)
    (w : 0 ≤ (view F E (flat (A.p (i-1)))).1)
    (P : Point) :
    plane b (A.normal i 0) P = ((view F E P).1,(view F E P).2.1) := by
  refine Prod.ext ?_ (e P).symm
  rw [first F E b e]
  have q := A.signed i (chart F E b e) u v w (P.1,P.2.1)
  apply Eq.trans _ q
  simp only [plane,line,excess,Side.slack]
  ring

#print axioms section_read
end Basis
end TriangleTree.Book.Jacket
