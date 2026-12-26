import SolverFanTolerance
import SolverFanJointEntry
import RigidDisk

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords point)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Book.Attach (compose)
open Error (Close)
set_option maxHeartbeats 300000

open SaddleMount.DividerPose (move_mix Pivot mix)
open Book.Attach.Regular (sq_eq mix_eq)

private theorem affine_turn (d o : V) (z : Spin) (p q v : V) (a : ℝ) :
    turnAt d z o (mix p q v a) = mix (turnAt d z o p) (turnAt d z o q)
      (turnAt d z o v) a := by
  have h := move_mix ⟨d,o,z.1,1-z.2⟩ p q v a
  simp only [Pivot.move,sub_sub_cancel] at h
  exact h

def rotation (d o : V) (z : Spin) (v : FreeNet.Spin.valid d z) : Placement where
  f p := coords (turnAt d z o (point p))
  cont := by
    simp only [turnAt,coords,SaddleKin.add,SaddleKin.sm,point,SaddleKin.transform,
      SaddleKin.cross,SaddleKin.sub]
    fun_prop
  rigid p q := by rw [sq_eq,sq_eq]; exact FreeNet.full_isometry v _ _ _
  affine p q u := by
    rw [mix_eq,affine_turn]
    exact congrArg coords (mix_eq (coords (turnAt d z o (point p)))
      (coords (turnAt d z o (point q))) u).symm

def shadow (P : Placement) (d o : V) (z : Spin) (v : FreeNet.Spin.valid d z) : Placement :=
  compose P (rotation d o z v)

theorem shadow_eq (P : Placement) (d o : V) (z : Spin) (v : FreeNet.Spin.valid d z)
    (q : V) : (shadow P d o z v).f (coords q) = P.f (coords (turnAt d z o q)) := rfl

theorem shadow_start {P Q : Placement} {d o : V} {z : Spin} (v : FreeNet.Spin.valid d z)
    (h : ∀ q : V, Q.f (coords q) = P.f (coords (turnAt d z o q))) :
    shadow P d o z v = Q :=
  placement_eq fun p => (h (point p)).symm

variable {U J : Type} [TopologicalSpace U] {P : U → Placement}

theorem shadow_cont (a : ContinuousAtPoints P) (d o : V) {z : U → Spin}
    (c : Continuous z) (v : ∀ x, FreeNet.Spin.valid d (z x)) :
    ContinuousAtPoints fun x => shadow (P x) d o (z x) (v x) := by
  apply a.comp (F := fun x => rotation d o (z x) (v x))
  intro p
  change Continuous (fun x => coords (turnAt d (z x) o (point p)))
  simp only [turnAt,coords,SaddleKin.add,SaddleKin.sm,point,SaddleKin.transform,
    SaddleKin.cross,SaddleKin.sub]
  fun_prop

variable (d o : J → V) (z : J → Spin) (v : ∀ i, FreeNet.Spin.valid (d i) (z i))

def chain (P : Placement) (d o : J → V) (z : J → Spin)
    (v : ∀ i, FreeNet.Spin.valid (d i) (z i)) (l : List J) :=
  l.foldl (fun Q i => shadow Q (d i) (o i) (z i) (v i)) P

def orbit (l : List J) (q : V) := l.foldr (fun i p => turnAt (d i) (z i) (o i) p) q

theorem chain_eq (P : Placement) (l : List J) (q : V) :
    (chain P d o z v l).f (coords q) = P.f (coords (orbit d o z l q)) := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih => exact ih (shadow P (d i) (o i) (z i) (v i))

theorem chain_cont (a : ContinuousAtPoints P) (d o : J → V) {u : J → U → Spin}
    (c : ∀ i, Continuous (u i)) (w : ∀ i x, FreeNet.Spin.valid (d i) (u i x)) (l : List J) :
    ContinuousAtPoints fun x =>
      chain (P x) d o (fun i => u i x) (fun i => w i x) l := by
  induction l generalizing P with
  | nil => exact a
  | cons i l ih => exact ih (shadow_cont a (d i) (o i) (c i) (w i))

theorem chain_start {A B : J → Placement} {Q R : Placement} {l : List J}
    (k : Itinerary A B Q l R)
    (init : ∀ i q, (B i).f (coords q) =
      (A i).f (coords (turnAt (d i) (z i) (o i) q))) : chain Q d o z v l = R := by
  induction k with
  | done => rfl
  | @next i l R _ ih =>
    change chain (shadow (A i) (d i) (o i) (z i) (v i)) d o z v l = R
    rw [shadow_start (v i) (init i)]
    exact ih

#print axioms chain_cont
#print axioms chain_start
end TriangleTree.Blade.Joint
