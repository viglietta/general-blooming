import SolverBookHingePivot
import SolverBookHingeTrack
import SolverSampleShellEmboss

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

namespace Grid
open SaddleKin (V coords)
open Attach
open TriangleTree.Blade.Joint (ContinuousAtPoints)
variable {r δ q θ : ℝ}

namespace Source
variable (X : Source I r δ)

def left (θ : ℝ) := X.base.left X.westPoly θ

def row (θ : ℝ) (i : A I) (q : ℝ) :=
  Mount.fitted (rows I) X.S .left (orderL I i).isLt (X.on_row i)
    (Clear.opened X.base.back θ) q

def col (j : B I) (q : ℝ) :=
  Mount.fitted (cols I) X.T .right (orderR I j).isLt (X.on_col j)
    Clear.unaltered q

def track (v : Blade I → ℝ) (θ : ℝ) : Template.Track I where
  L := (X.left θ).E
  U i := (X.row θ i (v (.inl i))).E
  V j := (X.col j (v (.inr j))).E

theorem track_start :
    X.track (Front.dial r (home I)) X.φ = X.model.first := rfl

theorem smooth {U : Type} [TopologicalSpace U] {v : U → Blade I → ℝ} {a : U → ℝ}
    (u : ∀ b, Continuous fun x => v x b) (c : Continuous a) :
    Template.Track.Smooth (fun x => X.track (v x) (a x)) := by
  have h : ContinuousAtPoints (fun x => Clear.opened X.base.back (a x)) :=
    fun P => Clear.swing_cont _ _ c (P:=fun _ => P) continuous_const
  constructor
  · exact fun P => h ((insert X.base.slice.place true).f P)
  · intro i
    exact smooth_leaf (Mount.good (rows I) X.S .left (orderL I i).isLt)
      true (C:=(X.model.row i).shape) h (u (.inl i))
  intro j
  exact smooth_leaf (Mount.good (cols I) X.T .right (orderR I j).isLt)
    false (C:=(X.model.col j).shape) (Template.Track.stand Clear.unaltered) (u (.inr j))

theorem pin (θ : ℝ) (f : Bool) :
    X.eastMount.pin (c I) (xor true f) = (X.left θ).pin (a I) f := by
  have e (j) : (X.left θ).vertex j = (Clear.opened X.base.back θ).f (X.west j) :=
    X.base.board_at (by omega) X.west_order _ (b:=true) j (X.west_in j).level
  cases f
  · change X.eastMount.vertex (c I+1) = (X.left θ).vertex (a I)
    rw [X.east_vertex,e,X.e1,X.w0]
    exact (motionless X.base.back θ X.spine.l).symm
  change X.eastMount.vertex (c I) = (X.left θ).vertex (a I+1)
  rw [X.east_vertex,e,X.e0,X.w1]
  exact (motionless X.base.back θ X.spine.u).symm

theorem row_pin (i : A I) (θ q : ℝ) (f : Bool) :
    (X.left θ).pin (rowAxis i) (xor false f) = (X.row θ i q).pin 0 f :=
  Mount.fixed_tip (rows I) X.S .left (orderL I i).isLt (X.on_row i)
    (Clear.opened X.base.back θ) X.base X.west_order (by omega) (rowAxis i)
    (fun j => (X.west_in j).level) (X.west_stitch i) q f

theorem col_pin (j : B I) (q : ℝ) (f : Bool) :
    X.eastMount.pin (colAxis j) (xor true f) = (X.col j q).pin 0 f :=
  Mount.fixed_tip (cols I) X.T .right (orderR I j).isLt (X.on_col j)
    Clear.unaltered X.base X.east_order (by omega) (colAxis j)
    (fun i => (X.east_in i).level) (X.east_stitch j) q f

theorem bonded (f : X.model.Fits μ) (v : Blade I → ℝ) (θ : ℝ) :
    X.model.Bonded f (X.track v θ) := by
  constructor
  · apply Mounted.line_up (A:=X.model.R) (C:=X.model.L) (x:=f.R) (y:=f.L)
      (h:=(Spread.right_bound (orderR I) _ f.seam f.cols)) (g:=(Spread.left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows))
    exact X.pin θ
  · intro i
    apply Mounted.line_up (A:=X.model.L) (C:=X.model.row i) (x:=f.L) (y:=f.row i)
      (h:=(Spread.left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows))
      (g:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))
    exact X.row_pin i θ (v (.inl i))
  intro j
  apply Mounted.line_up (A:=X.model.R) (C:=X.model.col j) (x:=f.R) (y:=f.col j)
    (h:=(Spread.right_bound (orderR I) _ f.seam f.cols))
    (g:=fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))
  exact X.col_pin j (v (.inr j))

#print axioms bonded
#print axioms smooth
end Source
end Grid
end TriangleTree.Book.Jacket
