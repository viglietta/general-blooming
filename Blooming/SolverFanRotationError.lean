import SolverFanCorrection

noncomputable section
namespace TriangleTree.Blade.Joint.Error
open SaddleShell (Point sqDist)
open Book.Spine (ip wedge sq_ge sq_smul square)
open FreeNet.Distributed.Twelve.Hinge (X Y Z Rigid)
set_option maxHeartbeats 360000

open FreeNet (Spin circleMap)
open SaddleKin (V)

variable {d : V} {g : Point → Point}

theorem rotated (a : 0 < SaddleKin.sq d) (p : Point) :
    circleMap d (corrected d g) p =
      p.1 • axis (ray g X) + p.2.1 • quarter (axis (ray g X)) + p.2.2 • Z 1 := by
  obtain ⟨u,v⟩ := FreeNet.components a 0 (axis (ray g X))
  simp only [Real.cos_zero,Real.sin_zero,mul_zero,mul_one,add_zero,sub_zero] at u v
  rw [circleMap,corrected,u,v]
  ext <;> simp [axis,quarter,Z] <;> ring

theorem decompose (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (a : 0 < SaddleKin.sq d) (p : Point) :
    g p - circleMap d (corrected d g) p = g 0 +
      (p.1 • (ray g X - axis (ray g X)) +
       p.2.1 • (ray g Y - quarter (axis (ray g X))) + p.2.2 • tilt g) := by
  rw [rotated a,tilt,smul_sub,smul_sub,smul_sub,sub_add_sub_comm,
    sub_add_sub_comm,← expansion k p,show ray g p = g p - g 0 from rfl,← add_sub_assoc,add_comm (g 0),sub_add_cancel]

def slope (s t ε : ℝ) := (ε+ε) / |s-t|
def allowance (s t ε R : ℝ) := ε + (|s|+5*R)*slope s t ε

variable {s t ε : ℝ}

theorem on_ball (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (dpos : 0 < SaddleKin.sq d)
    (ne : s ≠ t) (small : slope s t ε ≤ 1/4)
    (lo : Close (g (Z s)-Z s) ε) (hi : Close (g (Z t)-Z t) ε) (o : 0 < handed g)
    (p : Point) {R : ℝ} (size : Close p R) :
    Close (g p - circleMap d (corrected d g) p) (allowance s t ε R) := by
  obtain ⟨a,b⟩ := pinned k ne lo hi
  obtain ⟨x,y⟩ := (controlled k a small).2.2 o
  rw [decompose k dpos]
  apply (b.add (((x.scale p.1).add (y.scale p.2.1)).add (a.scale p.2.2))).widen
  obtain ⟨px,py,pz⟩ := size.coords
  unfold allowance slope
  linarith only [mul_le_mul_of_nonneg_right px a.nonneg,
    mul_le_mul_of_nonneg_right py a.nonneg,mul_le_mul_of_nonneg_right pz a.nonneg]

theorem measure {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (G : U → Point → Point) (c : ∀ q, Continuous fun x => G x q)
    (k : ∀ x, FreeNet.Distributed.Twelve.Hinge.Rigid (G x)) (dpos : 0 < SaddleKin.sq d) (ne : s ≠ t)
    (small : slope s t ε ≤ 1/4)
    (lo : ∀ x, Close (G x (Z s)-Z s) ε) (hi : ∀ x, Close (G x (Z t)-Z t) ε)
    {z : Spin} {y : U} (v : FreeNet.Spin.valid d z)
    (start : ∀ q, G y q = circleMap d z q) :
    ∃ f : U → Spin, Continuous f ∧ f y = z ∧ ∀ x, FreeNet.Spin.valid d (f x) ∧
      ∀ p R, Close p R → Close (G x p - circleMap d (f x) p) (allowance s t ε R) := by
  have h (x : U) := controlled (k x) (pinned (k x) ne (lo x) (hi x)).1 small
  have init := exact_start dpos v start
  have o := keep_sign G c (fun x => (h x).2.1) init.2
  refine ⟨fun x => corrected d (G x),corrected_cont G c d (fun x => (h x).1),
    init.1,fun x => ⟨valid dpos (h x).1,?_⟩⟩
  exact fun p _ hp => on_ball (k x) dpos ne small (lo x) (hi x) (o x) p hp

#print axioms measure
end TriangleTree.Blade.Joint.Error
