import SolverPairedWalk
import SolverPairedFrames
import SolverProductMatrix

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open SaddleKin (point)
set_option maxHeartbeats 550000

def axisValue (i : Fin 4) (p : Point) : ℝ :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

def probes (f : Point → Point) : Mat := fun i j =>
  let z := axisValue i (f (0,0,0))
  if j = 0 then axisValue i (f (1,0,0))-z else
  if j = 1 then axisValue i (f (0,1,0))-z else
  if j = 2 then axisValue i (f (0,0,1))-z else z

private theorem mix_point (P : Point) :
    mix3 (mix3 (mix3 (0,0,0) (1,0,0) (4*P.1)) (mix3 (0,0,0) (0,1,0) (4*P.2.1)) (1/2))
      (mix3 (0,0,0) (0,0,1) (2*P.2.2)) (1/2) = P := by
  ext <;> simp only [mix3] <;> ring

theorem act_probes (A : Placement) (P : Point) :
    act (probes A.f) (point P) = point (A.f P) := by
  have h := congrArg A.f (mix_point P)
  simp only [A.affine] at h
  rw [← h]
  ext <;> simp [act,coord,probes,axisValue,mix3,point] <;> ring

variable {Ω : Type} {s : Ω → Word} {p : Ω → Point}

theorem axis_read (v : Spatial s p) (i : Fin 4) :
    Scalar s (fun x => axisValue i (p x)) := by
  by_cases h : i = 0
  · exact v.fst.change fun _ => by simp [axisValue,h,SaddleKin.point]
  by_cases k : i = 1
  · exact v.snd.change fun _ => by simp [axisValue,k,SaddleKin.point]
  exact v.thd.change fun _ => by simp [axisValue,h,k,SaddleKin.point]

theorem probes_read (f : Ω → Point → Point)
    (h : ∀ p, Spatial s p → Spatial s (fun x => f x (p x))) (i j : Fin 4) :
    Scalar s (fun x => probes (f x) i j) := by
  have a := Scalar.zero s
  have b := Scalar.one s
  have z := axis_read (h (fun _ => (0,0,0)) ⟨a,a,a⟩) i
  by_cases k : j = 0
  · exact ((axis_read (h (fun _ => (1,0,0)) ⟨b,a,a⟩) i).sub z).change
      fun _ => by simp [probes,k]
  by_cases m : j = 1
  · exact ((axis_read (h (fun _ => (0,1,0)) ⟨a,b,a⟩) i).sub z).change
      fun _ => by simp [probes,m]
  by_cases n : j = 2
  · exact ((axis_read (h (fun _ => (0,0,1)) ⟨a,a,b⟩) i).sub z).change
      fun _ => by simp [probes,n]
  exact z.change fun _ => by simp [probes,k,m,n]

def closeMap (J : Joint) : Placement :=
  let u := FreeNet.Distributed.Twelve.Build.Motion.pose J 0
  Placement.ofRigid u.f u.f.continuous u.rigid

def lastMap (t : ℝ) (b : Bool) (J : Joint) : Placement :=
  Placement.ofRigid (lastStep t b J)
    (by
      unfold lastStep Joint.rotate
      apply J.frame.symm.continuous.comp
      have h := J.frame.continuous.comp (closeMap J).cont
      change Continuous (fun x => turn _ _ _ ((J.frame ∘ (closeMap J).f) x))
      unfold turn
      fun_prop)
    (fun _ _ => (J.rotate_rigid _ _ _ _ _).trans ((closeMap J).rigid _ _))

#print axioms act_probes
#print axioms probes_read
#print axioms lastMap
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
