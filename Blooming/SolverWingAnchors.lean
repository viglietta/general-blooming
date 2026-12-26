import SolverWingRadius
import SolverWingHandles

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint.Error (Close norm_coords)
open SaddleShell (Point)
open SaddleKin (coords V Side)
open Book.Attach (reach reach_pos reach_large vertex travel)
open Book.Clear (Cone)
open FanSample.Junction (Surface track image)
open FreeNet.Distributed.Twelve (Space)
namespace Budget
variable {r : ℝ} {d : Side} {p o : V} {n i : ℕ} {E : Type} [Fintype E]

open Book.Attach (Chord drive Incidence)
variable {a l : ℝ}

theorem drive_origin (h : Chord r a l) (d : Side) (s c : ℝ) :
    Close (coords (drive d r a l s c).o) (radius r) := by
  have u : 2/r^3 ≤ 3*reach r := by
    linarith only [(reach_large h.toSmall).2.2,reach_pos h.pos,
      show (2:ℝ)/r^3 = 2*(1/r^3) by ring]
  obtain ⟨x,y,z⟩ := h.origin
  have w : |(0:ℝ)| ≤ 3*reach r := by rw [abs_zero]; linarith only [reach_pos h.pos]
  cases d
  · exact radius_three h.toSmall (x.trans u) w (y.trans u)
  exact radius_three h.toSmall w (x.trans u) (z.trans u)

open Balance.Zigzag
theorem pivot (G : Incidence E n) (S : Space r n) (d : Side) (j : Cut n) :
    Close (coords (supportAxis (track G S d) d r j).o) (radius r) := by
  obtain ⟨u,v,w⟩ := order j
  have p := Book.Attach.sign d
  have h : Chord r ((track G S d).chordSlope (start j) (stop j) / reach r)
      ((track G S d).intercept (start j) (stop j)) :=
    ⟨S.toSmall,Book.Attach.chord_rate G S p (u.trans v) w,Book.Attach.chord_line G S p (u.trans v) w⟩
  exact drive_origin h d (2*0*0) 1

theorem anchor (G : Incidence E n) (S : Space r n) (d : Side) (k : i < n) :
    let C := track G S d
    Close (coords (d.hinge (1/r^3) (r^10) (C.line i) (C.slope i / reach r) 0)) (radius r) := by
  have p := Book.Attach.sign d
  have h : Chord r ((track G S d).slope i / reach r) ((track G S d).line i) :=
    ⟨S.toSmall,Book.Attach.small_rate G S p k,Book.Attach.small_line G S p k⟩
  have u := drive_origin h d 0 1
  dsimp only
  have e (a b : ℝ) : d.hinge (1/r^3) (r^10) b a 0 = (drive d r a b 0 1).o := by
    cases d <;> ext <;> simp [Side.hinge,drive,FreeNet.Distributed.Twelve.Lever.pivotL,
      FreeNet.Distributed.Twelve.Lever.pivotR,SaddleKin.leftH,SaddleKin.rightH,SaddleKin.line,sub_eq_add_neg]
  rw [e]
  exact u

#print axioms pivot
#print axioms anchor
end Budget
end TriangleTree.Crossing
