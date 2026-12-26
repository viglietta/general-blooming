import SolverSmallArcTurn

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open SaddleKin (V U B turn point coords)
open Set

theorem compact_hinge (d : V) (l h : ℝ) : IsCompact (domain (hinge d l h)) := by
  have e : domain (hinge d l h) = (fun z => (U d z,B d z)) '' Icc l h := by
    ext z
    constructor
    · intro t
      obtain ⟨u,k,r,s⟩ := recover t
      exact ⟨u,k,Prod.ext r s⟩
    rintro ⟨z,t,rfl⟩
    exact accepts d t
  rw [e]
  refine isCompact_Icc.image ?_
  have h₀ : Continuous (fun x : ℝ => 1 + SaddleKin.sq d * x^2) := by fun_prop
  have p (x : ℝ) : 1 + SaddleKin.sq d * x^2 ≠ 0 := (SaddleKin.chart_pos d x).ne'
  exact ((continuous_const.mul continuous_id).div h₀ p).prodMk
    ((continuous_const.mul (continuous_id.pow 2)).div h₀ p)

variable {l h : ℝ} {d a : V} {p : J → Point} {P : Point}

theorem mem_rotate : P ∈ swept (rotate d a l h p) ↔
    ∃ z ∈ Icc l h, P ∈ region (fun i => coords (turn d a z (point (p i)))) := by
  constructor
  · rintro ⟨x,y,r,t⟩
    obtain ⟨z,k,rfl,rfl⟩ := recover (d:=d) (l:=l) (h:=h) r
    rw [rotate_at] at t
    exact ⟨z,k,t⟩
  rintro ⟨z,k,t⟩
  exact ⟨_,_,accepts d k,by rwa [rotate_at]⟩

theorem mem_sweep {φ : ℝ} (u : 0 ≤ φ) (v : φ ≤ Real.pi) :
    P ∈ swept (sweep d a φ p) ↔
    ∃ z ∈ Icc φ Real.pi, P ∈ region (fun i => coords ((Book.Clear.swing d a z).move (point (p i)))) := by
  constructor
  · rintro ⟨x,y,r,t⟩
    obtain ⟨z,k,rfl,rfl⟩ := spine_recover u v r
    rw [sweep_at] at t
    exact ⟨z,k,t⟩
  rintro ⟨z,k,t⟩
  exact ⟨_,_,spine_accept u k,by rwa [sweep_at]⟩

#print axioms compact_hinge
#print axioms mem_rotate
#print axioms mem_sweep

end SweepTest
end TriangleTree.SmallTest
