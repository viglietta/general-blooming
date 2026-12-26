import EndMatch
import ShellProgram

noncomputable section
namespace SaddleShell.EndShift
open Set Real
variable {D W : Set Point} {μ : ℝ} (R : Model D μ) (U : Model W μ)

theorem left (i : Fin (R.n+1)) (p : ℝ) :
    R.mark i 0 p = world R.E (R.A.l i) R.t p := by
  simp [Model.mark,Model.physical,Corners.edge,placed,world,pos]

theorem right (i : Fin (R.n+1)) (p : ℝ) :
    R.mark i 1 p = world R.E (R.A.r i) R.t p := by
  simp [Model.mark,Model.physical,Corners.edge,placed,world,pos]

structure Connection (i : Fin (R.n+1)) (j : Fin (U.n+1)) (φ : ℝ) (H : Point ≃ₜ Point) :
    Prop where
  base : ∀ P, firstTwo (H (R.E.f P)) = sectionAt (R.K i) P
  blade : ∀ P, firstTwo (H (U.E.f P)) = inLeaf φ (sectionAt (U.K j) P).1 P.2.2
  align : ∀ u, U.mark j u 0 = R.mark i u 0
  root : (R.K i).shift = -inset φ R.t U.t
  leaf : (U.K j).shift = -inset φ U.t R.t
  l : (U.K (U.A.left j)).shift =
    adjust (U.K j) (U.K (U.A.left j)) (inset φ U.t R.t)
      (run (R.K i) (R.K (R.A.left i)) (inset φ R.t U.t) (R.K (R.A.left i)).shift)
  r : (U.K (U.A.right j)).shift =
    adjust (U.K j) (U.K (U.A.right j)) (inset φ U.t R.t)
      (run (R.K i) (R.K (R.A.right i)) (inset φ R.t U.t) (R.K (R.A.right i)).shift)

variable {R U}
theorem Connection.corners {i j φ H} (C : Connection R U i j φ H)
    (hφ : φ ∈ Icc (4*π/9) (5*π/9))
    (rigid : ∀ P Q, sqDist (H P) (H Q) = sqDist P Q)
    (u p : ℝ) (hu : u = 0 ∨ u = 1) (hp : p = 0 ∨ p = 1) :
    U.mark j u p = R.mark i u p := by
  rcases hp with rfl|rfl
  · exact C.align u
  have a := (C.align 0).symm
  have b := (C.align 1).symm
  rw [left,left] at a
  rw [right,right] at b
  rcases hu with rfl | rfl
  · rw [left,left]
    exact (match_rear _ _ _ _ R.F.small.1 (R.A.distinct i).symm
      (U.A.distinct j).symm _ _ H rigid hφ C.base C.blade a b C.root C.leaf C.l).symm
  · rw [right,right]
    exact (match_rear _ _ _ _ R.F.small.1 (R.A.distinct i)
      (U.A.distinct j) _ _ H rigid hφ C.base C.blade b a C.root C.leaf C.r).symm

end SaddleShell.EndShift
