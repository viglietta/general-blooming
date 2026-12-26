import StripPositiveOriented
import StripSocketApprox
import StripTopologyMetric

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius radial radial_spec rootPlane normalBits)
open SaddleMount.Strip.Source.Station (supportRaw supportRaw_eq)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot)
open SaddleMount.Strip (value)
open SaddleKin (V Frame sm sq dot qDir sub)
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} (J : SingleCut.Instance m) (b : Blade J)

def oldFrame := (build J).frame (explicit_scale J) (.inr b)
def oldAngle := (build J).angle (explicit_scale J) 0 (initial J) (.inr b)
def offset (a : Plane) := weight a * (a.2:ℝ)
def raw (a : Plane) := SaddleKin.point (normal a)

theorem old_axis : (oldFrame J b).y = SaddleKin.normalized (qDir (sourceRadius (wire J)^10)) := by
  cases b <;> rfl

theorem old_anchor : Front.depth (sourceRadius (wire J)) (oldFrame J b).origin = 0 := by
  rcases b with l|k
  · exact Front.hinge_q .left (((build J).board (explicit_scale J)).row l) 0
  exact Front.hinge_q .right (((build J).board (explicit_scale J)).col k) 0

theorem normal_base : raw (datum J) = baseN (oldFrame J b) := by
  rw [baseN,old_axis,raw,normal,weight,datum,(supportRaw_eq _).1,radial_spec]
  unfold SaddleMount.EffectivePlane.len
  have x : inner (SaddleMount.Strip.Source.Z (sourceRadius (wire J)))
      (SaddleMount.Strip.Source.Z (sourceRadius (wire J))) =
      sq (qDir (sourceRadius (wire J)^10)) := by
    simp [inner,SaddleMount.Strip.Source.Z,SaddleKin.sq,qDir,dot]
  rw [x]
  ext <;> simp [SaddleMount.Strip.Source.Z,SaddleKin.point,SaddleKin.normalized,qDir,sm,one_div]

theorem offset_base : offset (datum J) = dot (baseN (oldFrame J b)) (oldFrame J b).origin := by
  rw [←normal_base,offset,raw]
  have z := old_anchor J b
  unfold normal datum
  rw [(supportRaw_eq _).1,(supportRaw_eq _).2,radial_spec]
  simp only [SaddleMount.Strip.Source.Z,SaddleKin.point,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,dot]
  unfold Front.depth SaddleKin.Q at z
  linear_combination weight (supportRaw (radial (wire J))) * z

theorem point_raw {a : Plane} {p : Vec} (h : value p a = 0) :
    dot (SaddleKin.point (lift p)) (raw a) = offset a := plane_point h

theorem normal_blade_at (k : ℕ) :
    dot (SaddleKin.point (lift (label J (.inr b) k))) (bladeN (oldFrame J b) (oldAngle J b)) =
      dot (bladeN (oldFrame J b) (oldAngle J b)) (oldFrame J b).origin := by
  rw [Frame.flip,label_spec]
  exact on_blade (build J) (explicit_scale J) b (initial J) ((view J (.inr b)).atNum k)

theorem normal_blade_sign (k : ℕ) :
    dot (SaddleKin.point (lift (label J (parent J (.inr b)) k))) (bladeN (oldFrame J b) (oldAngle J b)) ≤
      dot (bladeN (oldFrame J b) (oldAngle J b)) (oldFrame J b).origin := by
  rw [Frame.flip]
  apply above_parent (build J) (explicit_scale J) b
  let i := parent J (.inr b)
  let W := view J i
  change lift (label J i k) ∈ ((build J).panelAt (explicit_scale J) (initial J) i).front
  rw [label_spec]
  apply ((build J).front_iff _ _ _ _).mpr
  refine ⟨W.atNum k,?_,rfl⟩
  rw [←Scheme.region_eq _ _ (initial J)]
  exact W.P.mem (W.P.labels W.i (W.select k))

#print axioms offset_base
#print axioms normal_blade_at
#print axioms normal_blade_sign
end PairedInteger.Strip.Socket
end
