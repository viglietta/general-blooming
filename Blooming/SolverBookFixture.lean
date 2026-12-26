import SolverBookPanel
import SolverBookGuard

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin SaddleMount
open FreeNet.Distributed.Twelve.Front (move flat five lift depth axis)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

variable {r s t : ℝ} {L R : Rail r} {b : Box} {x y : SaddlePolygon.Point}

def model (L R : Rail r) (b : Box) :=
  Pair.mount r L.i R.i L.A R.A (fstBand b) (sndBand b) true

structure Prepared (L R : Rail r) (b : Box) (x y : SaddlePolygon.Point) : Prop where
  l : Front.Sound .left L
  h : Front.Sound .right R
  left : x ∈ Front.Panel L
  right : y ∈ Front.Panel R
  top : (sndBand b).hi ≤ 4
  above : (model L R b).lower x.1 ≤ x.2
  below : y.2 ≤ (model L R b).upper y.1
  first : b = none → (model L R b).h + (model L R b).l * (x.1-R.i) + r^46 ≤ x.2
  last : b = none → y.2 ≤ (model L R b).h - (model L R b).k * (y.1-L.i) - r^46

namespace Prepared
variable (f : Prepared L R b x y)
include f

theorem properties : (model L R b).Design r ∧
    |(Pair.axisL r L.A).sq| ≤ 3 ∧ |(Pair.axisR r R.A).sq| ≤ 3 :=
  Pair.mounted f.l.toSmall L.row R.row f.l.direction (abs_le.mp L.slope).2
    f.h.direction (abs_le.mp R.slope).2 _ _ _

theorem extents : (model L R b).Extents r x.1 x.2 y.1 y.2 :=
  ⟨(f.l.panel_width f.left).1,(f.h.panel_width f.right).1,
    (f.h.panel_width f.right).2,f.above,f.below⟩

theorem depths :
    let P := model L R b
    0 ≤ P.depthL r x.1 x.2 ∧ P.depthL r x.1 x.2 ≤ 2/r^3 ∧
    0 ≤ P.depthR r y.1 y.2 ∧ P.depthR r y.1 y.2 ≤ 2/r^3 := by
  have p := f.l.pos
  have w : 3*(1/r^3)/2 ≤ 2/r^3 := by
    rw [show (2:ℝ)/r^3 = 2*(1/r^3) by ring]
    linarith only [show 0 < 1/r^3 by positivity]
  obtain ⟨a,c⟩ := f.l.shallow f.left
  obtain ⟨d,e⟩ := f.h.shallow f.right
  exact ⟨a,c.trans w,d,e.trans w⟩

theorem left_turn (s t : ℝ) :
    let P := model L R b
    let α := P.chart r (Pair.axisL r L.A).sq (Pair.axisR r R.A).sq s t
    move .left L (r^27*s/2) x = (P.Lft α x.1 x.2).spatial := by
  intro P α
  unfold move Front.rotate Front.hinge
  rw [f.l.base]
  exact Pair.leftTurn_eq f.properties.1 (A:=L.A) rfl rfl _ s t x.1 x.2

theorem right_turn (s t : ℝ) :
    let P := model L R b
    let α := P.chart r (Pair.axisL r L.A).sq (Pair.axisR r R.A).sq s t
    move .right R (r^27*t/2) y = (P.Rgt α y.1 y.2).spatial := by
  intro P α
  unfold move Front.rotate Front.hinge
  rw [f.h.base]
  exact Pair.rightTurn_eq f.properties.1 (B:=R.A) rfl rfl _ s t y.1 y.2

theorem chart (hs : |s| ≤ 5) (ht : |t| ≤ 5)
    (safe : b ≠ none → 1/2 ≤ max ((fstBand b).dist 1 s) ((sndBand b).dist 1 t)) :
    Front.Far r (move .left L (r^27*s/2) x) (move .right R (r^27*t/2) y) := by
  obtain ⟨D,hm,hn⟩ := f.properties
  obtain ⟨ql,ql',qr,qr'⟩ := f.depths
  rw [f.left_turn s t,f.right_turn s t]
  intro bad
  by_cases e : b = none
  · exact (D.precise_chart_clear ⟨f.extents,f.first e,f.last e⟩ ql ql' qr qr' hm hn hs ht)
      ⟨bad.1,bad.2.1,bad.2.2⟩
  exact (D.chart_clear f.extents ql ql' qr qr' hm hn hs ht (fun _ => safe e))
    ⟨bad.1,bad.2.1,bad.2.2⟩

end Prepared
#print axioms Prepared.chart
end TriangleTree.Book.Clear
