import SolverSampleCharts
import KinematicSeparation

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve (interceptAt)
open Book.Attach (tangent)

def roll (d : Side) (r : ℝ) (i : ℕ) (a t : ℝ) (p : V) : V :=
  turn (d.axis (r^10) a) (hinge d r (interceptAt r (d.base 1) i) a 0) t p

def flat (d : Side) (r : ℝ) (i : ℕ) (a : ℝ) :=
  firstFlat (d.axis (r^10) a) (d.rate (tangent r i) (r^10) a)

def Closed (w : Weights) := 0 ≤ w.a ∧ 0 ≤ w.b ∧ w.a + w.b ≤ 1

def Chart.contains {m : ℕ} (C : Chart m) (p : V) :=
  ∃ (j : Fin (m+1)) (w : Weights), Closed w ∧ p = SaddleKin.point ((C.chain.face j).atPoint w)

def Chart.core {m : ℕ} (C : Chart m) (p : V) :=
  ∃ (j k : Fin (m+1)) (v : ℝ), 0 ≤ v ∧ v ≤ 1 ∧
    p = add (sm v (C.sample j)) (sm (1-v) (C.sample k))

variable {r I a b t : ℝ} {i : ℕ} {d : Side} {A P : V}

theorem roll_fixed (y : ℝ) :
    roll d r i a t (hinge d r (interceptAt r (d.base 1) i) a y) =
      hinge d r (interceptAt r (d.base 1) i) a y := by
  cases d
  · exact left_fixed _ _ _ _ _ _ _
  · exact right_fixed _ _ _ _ _ _ _

theorem roll_affine (v : ℝ) :
    roll d r i a t (add (sm v A) (sm (1-v) P)) =
      add (sm v (roll d r i a t A)) (sm (1-v) (roll d r i a t P)) := by
  unfold roll
  generalize hinge d r (interceptAt r (d.base 1) i) a 0 = H
  generalize d.axis (r^10) a = z
  ext <;> simp only [turn,transform,sm,add,SaddleKin.sub,cross] <;> ring

theorem hinge_mix (x y v : ℝ) :
    add (sm v (hinge d r I a x)) (sm (1-v) (hinge d r I a y)) =
      hinge d r I a (v*x + (1-v)*y) := by
  cases d <;> ext <;> simp only [hinge,Side.hinge,leftH,rightH,line,sm,add] <;> ring

theorem Chart.core_sample {m : ℕ} (C : Chart m) (j : Fin (m+1)) : C.core (C.sample j) := by
  refine ⟨j,j,0,le_rfl,zero_le_one,?_⟩
  ext <;> simp [add,sm]

theorem Chart.core_plane {m : ℕ} {C : Chart m} (h : C.core P) :
    C.side.plane C.station C.tilt C.rise C.rate P := by
  obtain ⟨j,k,v,_,_,rfl⟩ := h
  have a := C.sample_plane j
  have b := C.sample_plane k
  cases e : C.side <;> rw [e] at a b <;>
    simp only [Side.plane,leftPlane,rightPlane,add,sm] at a b ⊢ <;> rw [a,b] <;> ring

theorem Chart.convex_mem {m : ℕ} {C : Chart m} {S : Set SaddleShell.Point}
    (h : C.contains P) (s : Convex ℝ S) (a : coords C.apex ∈ S) (b : coords C.pivot ∈ S)
    (f : ∀ k, coords (C.sample k) ∈ S) : coords P ∈ S := by
  obtain ⟨k,w,⟨l,v,t⟩,rfl⟩ := h
  have c : coords (C.before k) ∈ S := by
    induction k using Fin.cases with
    | zero => rw [C.before_zero]; exact b
    | succ j => rw [C.before_succ]; exact f _
  obtain ⟨z,q,e⟩ := s.exists_mem_add_smul_eq a c l v
  change w.a • coords C.apex + w.b • coords (C.before k) + (1-w.a-w.b) • coords (C.sample k) ∈ S
  rw [← e]
  exact s q (f _) (add_nonneg l v) (by linarith only [t]) (by ring)

#print axioms Chart.core_plane
#print axioms Chart.convex_mem
#print axioms roll_fixed

end TriangleTree.FanSample
