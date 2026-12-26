import SolverSampleShellDrift
import SolverSampleShellSeat

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Joint
open Polygon
variable {l : ι} {a p : ℝ}

def mouth (A : Corner L μ i j) (p t : ℝ) : Point := (A.X p,A.Y p,p*t)

theorem corner_trip (F : Panel L μ) (A : Corner L μ i j) (B : Corner L μ i l)
    (ne : j ≠ l) (q : Travel (L i) (L j) b D a) (p t : ℝ) :
    Trip (L i) (L j) (mouth A 0 t) (mouth B 0 t) (mouth A p t) b D a p t := by
  have ax : line (L i) (mouth A 0 t) = 0 := by
    simp only [line,mouth,Corner.X,Corner.Y,zero_mul,add_zero,excess]
    have k := A.first
    unfold Side.slack at k
    linarith only [k]
  have ay : line (L j) (mouth A 0 t) = 0 := by
    simp only [line,mouth,Corner.X,Corner.Y,zero_mul,add_zero,excess]
    have k := A.second
    unfold Side.slack at k
    linarith only [k]
  have bx : line (L i) (mouth B 0 t) = 0 := by
    simp only [line,mouth,Corner.X,Corner.Y,zero_mul,add_zero,excess]
    have k := B.first
    unfold Side.slack at k
    linarith only [k]
  have by' : line (L j) (mouth B 0 t) < 0 := by
    simp only [line,mouth,Corner.X,Corner.Y,zero_mul,add_zero,excess]
    have k := B.margin j A.different ne.symm
    unfold Side.slack at k
    linarith only [k,F.small.1]

  have h := abs_pos.mp (F.small.1.trans_le A.angle)
  refine ⟨ax,bx,?_,zero_mul t,zero_mul t,rfl,?_,sign_of_gap ax bx ay by'⟩
  · simp only [line,mouth,Corner.X,Corner.Y,excess]
    have e := (Side.corner h A.first A.second p).1
    unfold Side.slack at e
    rw [q.1] at e
    linarith only [e]
  simp only [mouth,along,Corner.X,Corner.Y]
  have g := q.leg h
  unfold displacement at g
  linear_combination p*g

def endVal (f : Bool) : ℝ := if f then 1 else 0
variable {n : ℕ} (M : Profile n μ) (u : Fin (n+1))

def tip (f : Bool) (p : ℝ) :=
  placed (thickness μ) (M.A.edge u (endVal f) p)

theorem near (p : ℝ) : tip M u false p = mouth (M.A.l u) p (thickness μ) := by
  simp [tip,placed,Corners.edge,endVal,mouth]

theorem far (p : ℝ) : tip M u true p = mouth (M.A.r u) p (thickness μ) := by
  simp [tip,placed,Corners.edge,endVal,mouth]

theorem trip (f : Bool) (p : ℝ) (q : Travel (M.K u) (M.K (adj u f)) b D a) :
    Trip (M.K u) (M.K (adj u f)) (tip M u f 0) (tip M u (!f) 0) (tip M u f p)
      b D a p (thickness μ) := by
  cases f
  · simp only [adj,Bool.false_eq_true,ite_false,← M.left u,near,far,Bool.not_false] at q ⊢
    exact corner_trip M.F (M.A.l u) (M.A.r u) (M.A.distinct u) q p _
  simp only [adj,ite_true,← M.right u,near,far,Bool.not_true] at q ⊢
  exact corner_trip M.F (M.A.r u) (M.A.l u) (M.A.distinct u).symm q p _

#print axioms trip
end Joint
end TriangleTree.Book.Jacket
