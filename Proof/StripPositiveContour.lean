import StripPositiveLoop
import StripPositiveBoth
import StripTopologyCover

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open SaddleMount.EffectivePlane (lift det meet err)
open SaddleMount.Strip (Weld placement parameter fresh value)
variable {d e : ℕ} {a b : Plane} {s : Fin d → Plane} {t : Fin e → Plane}

def triplePoint (a : Plane) (s : Fin d → Plane) (k : Fin d) :=
  meet a (s (back k)) (s k)

structure Contour (a : Plane) (s : Fin d → Plane) : Prop where
  count : 3 ≤ d
  unit : dot a.1 a.1 = 1
  transverse : ∀ k, det a (s (back k)) (s k) ≠ 0
  inside : ∀ k l, l ≠ k → l ≠ back k → residual (s l) (lift (triplePoint a s k)) < 0

namespace Contour
variable (C : Contour a s)

def localAt (a : Plane) (s : Fin d → Plane) (k : Fin d) : SaddlePolygon.Point :=
  let v := SaddleMount.Strip.chart a (triplePoint a s k)
  (v.1,v.2.1)

include C

theorem read : ∀ k, world a ((localAt a s k).1,(localAt a s k).2,0) =
    lift (triplePoint a s k) := by
  intro k
  have v := (SaddleMount.EffectivePlane.incidence (C.transverse k)).1
  apply Seam.world_point C.unit
  rw [value]
  change dot (triplePoint a s k) a.1 = _ at v
  rw [v,sub_self,Rat.cast_zero,neg_zero]

theorem hit (k : Fin d) :
    let p := lift (triplePoint a s k)
    residual a p = 0 ∧ residual (s (back k)) p = 0 ∧ residual (s k) p = 0 := by
  obtain ⟨u,v,w⟩ := SaddleMount.EffectivePlane.incidence (C.transverse k)
  simp only [triplePoint,SaddleMount.EffectivePlane.residual,SaddleMount.EffectivePlane.lift_dot,
    u,v,w,sub_self,and_self]

theorem last (k : Fin d) : residual (s k) (lift (triplePoint a s (step k))) = 0 := by
  have f := (C.hit (step k)).2.1
  rwa [back_step] at f

theorem support (k i : Fin d) : residual (s k) (lift (triplePoint a s i)) ≤ 0 := by
  by_cases e : k=i
  · subst k
    exact (C.hit i).2.2.le
  by_cases f : k=back i
  · subst k
    exact (C.hit i).2.1.le
  exact (C.inside _ _ e f).le

theorem strict (k : Fin d) : strictSide (localAt a s) k := by
  let q := s k
  let u : ℝ := dot (SaddleMount.Strip.U a) q.1
  let w : ℝ := dot (SaddleMount.Strip.W a) q.1
  let v := (a.2:ℝ) * dot a.1 q.1 - q.2
  let f := fun X : SaddlePolygon.Point => u*X.1 + w*X.2 + v
  have r (l) : f (localAt a s l) = residual (s k) (lift (triplePoint a s l)) := by
    rw [←C.read l,SaddleMount.EffectivePlane.residual,SaddleMount.Strip.world_inner]
    unfold f u w v q
    ring
  refine ⟨u,w,v,(r _).trans (C.hit k).2.2,(r _).trans (C.last k),fun l h j => ?_⟩
  exact (r _).trans_lt (C.inside _ _ h (fun g => j (by rw [g,step_back])))

def cycle : Cycle d := Classical.choose (oriented C.count C.strict)

theorem at_vertex (k : Fin d) :
    C.cycle.spatial (placement C.unit) k = lift (triplePoint a s k) := by
  have v : C.cycle.p = localAt a s := Classical.choose_spec (oriented C.count C.strict)
  rw [Cycle.spatial,v]
  exact C.read k

theorem supported (k : Fin d) :
    C.cycle.Supported (placement C.unit) k (s k) := by
  constructor
  · rw [C.at_vertex]
    exact (C.hit k).2.2
  · rw [C.at_vertex]
    exact C.last k
  intro i
  rw [C.at_vertex]
  exact C.support k i

#print axioms supported
end Contour
end PairedInteger.Strip.Topology
end
