import AxisPins
import AxisMounted
import SolverBookReaderPlane

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook AxisChart
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

open TriangleTree.Deform


open Blade.Joint (Corner)
open Development

variable {f : Tag I → Face} {p : Casing.Site I → Point} {Q : Points I}

structure MarkedAt (q : Casing.Site I → Point) (x : Tag I → Face) : Prop where
  low : (x (hubR I)).lo = q (false,lowID I)
  high : (x (hubR I)).hi = q (false,highID I)
  west : (x (hubL I)).apex = q (false,westID I)
  east : (x (hubR I)).apex = q (false,eastID I)
  base : (x (hubL I)).lo = (x (hubR I)).lo
  tip : (x (hubL I)).hi = (x (hubR I)).hi

theorem chosen (q : Casing.Site I → Point) (H : Calibration I f p)
    (hi : H.address (hubR I) .hi = axisHi I) (lo : H.address (hubR I) .lo = axisLo I)
    (east : H.address (hubR I) .apex = eastApex I) (west : H.address (hubL I) .apex = westApex I)
    (l : (f (hubL I)).lo = (f (hubR I)).lo) (h : (f (hubL I)).hi = (f (hubR I)).hi) :
    MarkedAt I q (H.copy (triangles I q)) := by
  have z (i : Tag I) (v : Corner) :
      v.get (H.copy (triangles I q) i) = q (H.address i v) := by
    rw [H.get]
    have u (c : Corner) : c.get (triangles I q (Rim.top i)) =
        q (siteIDs I (Rim.top i) c) := by
      rw [←Calibration.top_eq]
      cases c <;> rfl
    exact u _
  exact ⟨(z (hubR I) .lo).trans (congrArg q lo),(z (hubR I) .hi).trans (congrArg q hi),
    (z (hubL I) .apex).trans (congrArg q west),(z (hubR I) .apex).trans (congrArg q east),
    (z (hubL I) .lo).trans ((congrArg q (H.common (hubL I) (hubR I) .lo .lo l)).trans (z (hubR I) .lo).symm),
    (z (hubL I) .hi).trans ((congrArg q (H.common (hubL I) (hubR I) .hi .hi h)).trans (z (hubR I) .hi).symm)⟩

theorem from_actual {μ : ℝ} (fit : (ref I).model.Fits μ)
    (a : ((ref I).model.wrap fit).Closed) (Q : Points I) :
    ∃ H : Calibration I (ref I).front ((ref I).model.wrap fit).position,
      Anchors I Q (H.copy (triangles I (locatedAt I Q))) := by
  let X := ref I
  obtain ⟨_,e,d⟩ := (X.model.wrap fit).positive_gap a
  obtain ⟨H,w₁,w₂,w₃,w₄⟩ := X.calibrated fit a e d
  have r := hubs_agree (F:=X.file) (v:=Front.dial (Crossing.Canonical.parameter I) (home I)) (θ:=X.φ) X.h.rows X.h.cols
  have e := chosen I (locatedAt I Q) H w₁ w₂ w₃ w₄ r.1 r.2
  exact ⟨H,e.low,e.high,e.west,e.east,e.base,e.tip⟩

#print axioms from_actual
end TriangleTree.Book.Jacket.Repaired
end
