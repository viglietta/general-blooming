import SolverFanJointFlat
import SolverFanJointPlane
import SolverBookHubPlan
import SolverDeformHub

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Attach
open Clear (ambient first spin)
open TriangleTree.Blade.Joint (flat_zero in_plane)
open SaddleShell (Point volume)
open Crossing (transport)
open Spine (edge radial turn ip wedge)
open Deform (orient)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

private theorem coplanar {f : Face} {p : Point}
    (a : 0 < Spine.size f) (h : orient f.hi f.lo f.apex p = 0) :
    ∃ w, p = f.atPoint w := by
  apply in_plane a
  rw [show turn (edge f) (radial f) (p-f.hi) = orient f.hi f.lo f.apex p by
    unfold Spine.turn Spine.edge Spine.radial Spine.ip Spine.wedge orient volume; ring]
  exact h

variable {k : ℕ} {r t l u : ℝ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {f g : Face}

theorem hub_volume (pos : 0 < t) (small : t ≤ r^140)
    (left : g = transport (ambient S T (Front.dial r (home I)) (first S T t) (.inl none))
      (coverL I S T l u))
    (right : f = transport (ambient S T (Front.dial r (home I)) (first S T t) (.inr none))
      (coverR I S T l u))
    (proper : 0 < Spine.size f) : orient f.hi f.lo f.apex g.apex ≠ 0 := by
  intro h
  have m := coplanar proper h
  rw [left,right] at m
  have a := Clear.chart_ok (binding I S T) pos small
  have v : 0 < Real.sin (first S T t) :=
    Real.sin_pos_of_pos_of_lt_pi a.1 (a.2.1.trans_lt (half_lt_self Real.pi_pos))
  exact v.ne' (flat_zero I S T (s:=l) (t:=u) (z:=spin (first S T t))
    (F:=ambient S T (Front.dial r (home I)) (first S T t) (.inl none))
    (E:=ambient S T (Front.dial r (home I)) (first S T t) (.inr none)) (fun _ => rfl) m)

#print axioms hub_volume
end TriangleTree.Book.Output
