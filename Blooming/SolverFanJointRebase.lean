import SolverFanJointLift
import SolverWingFans

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open Crossing (transport placed)
variable {ι U : Type} [TopologicalSpace U] {m : ℕ} {E : U → Placement}
    {P : Placement} {f : ι → Face} {g : U → Face} {C : U → Chain m}

def rebase (P : Placement) (f : ι → Face) : ι → Face :=
  fun i => unplace P (f i)

theorem unplace_transport (P : Placement) (a : Face) :
    unplace P (transport P a) = a := by
  simp only [unplace,transport,source_cancel]

theorem unplace_applied {a b : Face} (h : a = transport P b) : unplace P a = b := by
  rw [h,unplace_transport]

theorem unplace_at (P : Placement) (a : Face) (w : Weights) :
    (unplace P a).atPoint w = source P (a.atPoint w) :=
  placed (inverse P) a w

theorem safe (P : Placement) (h : Safe f) : Safe (rebase P f) := by
  intro i j ne x y mx px my py eq
  apply h i j ne x y mx px my py
  simp only [rebase,unplace_at] at eq
  exact (inverse P).injective eq

theorem moving (c : ContinuousAtPoints E) (h : Book.Spine.Moving g) :
    Book.Spine.Moving fun x => unplace (E x) (g x) :=
  ⟨source_cont c h.lo,source_cont c h.hi,source_cont c h.apex,
    fun x => by rw [unplace_size]; exact h.pos x⟩

theorem pose_moving (c : ContinuousAtPoints E) (h : Moving fun x => (C x).pose) :
    Moving fun x => ((C x).back (E x)).pose :=
  ⟨source_cont c h.apex,source_cont c h.pivot,fun i => source_cont c (h.sample i)⟩

theorem SameLengths.back {a b : Face} (h : SameLengths a b) (P : Placement) :
    SameLengths (unplace P a) b :=
  ⟨(source_distance P _ _).trans h.hi,(source_distance P _ _).trans h.base,
    (source_distance P _ _).trans h.lo⟩

end TriangleTree.Blade.Joint

namespace TriangleTree.Crossing.Fans
open Blade Blade.Joint
open SaddleShell (Placement)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
variable {ι : Type} {k : ℕ} {I : SingleCut.Instance k} {f : ι → Face}

def back (M : Fans I f) (P : Placement) : Fans I (rebase P f) where
  left i := (M.left i).back P
  right j := (M.right j).back P
  addrL := M.addrL
  addrR := M.addrR
  faceL i k := congrArg (unplace P) (M.faceL i k)
  faceR j k := congrArg (unplace P) (M.faceR j k)
  separate := M.separate

theorem back_cost (M : Fans I f) (P : Placement) (r : ℝ) :
    (M.back P).cost r = M.cost r := by
  funext j
  cases j with
  | inl i => exact (M.left i).back_cost P _ _
  | inr i => exact (M.right i).back_cost P _ _

#print axioms back_cost
end TriangleTree.Crossing.Fans
