import SolverSampleShellPin
import SolverSampleShellMatched
import SolverFanBallTip

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Joint

variable {n m : ℕ} {A : Profile n μ} {C : Profile m μ} {i : Fin (n+1)} {j : Fin (m+1)}
  {rev : Bool} {I' J' : Side} {a p : ℝ} {X Y Z U V W : Point}

theorem Trip.sectionAt (w : Trip H I X Y Z b D a p t) :
    plane b H Z = (sign b*p*D,sign b*p*t) := by
  unfold plane
  rw [w.z,w.depth]
  exact Prod.ext (by ring) (by ring)

theorem match_trip (g : Joint A.E C.E (A.K i) (C.K j) μ φ b)
    (d : Trip (A.K i) I' X Y Z b (offset μ φ) a p (thickness μ))
    (e : Trip (C.K j) J' U V W b (offset μ φ) a p (thickness μ))
    (x : A.E.f X = C.E.f U) (y : A.E.f Y = C.E.f V) :
    A.E.f Z = C.E.f W := by
  apply g.unique _ x y _ _ e.distinct
  · rw [d.sectionAt,e.sectionAt]
    exact (miter_slice g.angle.aligned (sign b*p)).symm
  · rw [d.at_start,e.at_start]
  rw [d.at_end,e.at_end,width_eq x y d.old_length e.old_length]

theorem match_tip (g : Joint A.E C.E (A.K i) (C.K j) μ φ b)
    (l : Spread.Matched A.K C.K i j b rev (offset μ φ))
    (e : ∀ f, A.E.f (tip A i (xor rev f) 0) = C.E.f (tip C j f 0)) (f : Bool) (p : ℝ) :
    A.E.f (tip A i (xor rev f) p) = C.E.f (tip C j f p) := by

  obtain ⟨_,_,s,t⟩ := l f
  apply match_trip (A:=A) (C:=C) (i:=i) (j:=j) g
    (trip A i (xor rev f) p s) (trip C j f p t) (e f)
  rw [show (!(xor rev f)) = xor rev (!f) by cases rev <;> cases f <;> decide]
  exact e _

theorem interpolate (A : Profile n μ) (i : Fin (n+1)) (u p : ℝ) :
    Block.mark A i u p =
      mix3 (A.E.f (tip A i false p)) (A.E.f (tip A i true p)) u := by
  rw [← A.E.affine]
  unfold Block.mark Block.physical
  apply congrArg A.E.f
  simp [tip,endVal,Corners.edge,placed,mix3]
  ring

theorem seam (g : Joint A.E C.E (A.K i) (C.K j) μ φ b)
    (l : Spread.Matched A.K C.K i j b rev (offset μ φ))
    (e : ∀ f, A.E.f (tip A i (xor rev f) 0) = C.E.f (tip C j f 0)) (u p : ℝ) :
    Block.mark A i u p = Block.mark C j (parameter rev u) p := by
  rw [interpolate,interpolate]
  cases rev
  · exact congrArg₂ (fun r s => mix3 r s u) (match_tip g l e false p) (match_tip g l e true p)
  rw [← match_tip g l e false p,← match_tip g l e true p]
  simp only [Bool.xor_true,parameter,ite_true,Bool.not_true,Bool.xor_false]
  simp only [mix3,sub_sub_cancel,add_comm]

#print axioms match_tip
#print axioms seam
end Joint
end TriangleTree.Book.Jacket
