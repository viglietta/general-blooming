import SolverFanPreimage

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point Placement)
open Crossing

variable {m : ℕ} {C D : Chain m} {P Q : Pose m} {E : Placement}

structure Matches (P Q : Pose m) (E : Placement) : Prop where
  apex : E.f Q.apex = P.apex
  pivot : E.f Q.pivot = P.pivot
  head : E.f (Q.sample 0) = P.sample 0

theorem Frame.eq {A B : Frame} (e : A.e = B.e) (n : A.n = B.n) : A = B := by
  cases A
  cases B
  dsimp only at e n
  subst_vars
  rfl

theorem carry_fixed (a : P.apex = Q.apex) (b : P.pivot = Q.pivot)
    (c : P.sample 0 = Q.sample 0) (x : Point) : P.carry Q x = x := by
  have h : P.frame = Q.frame := by
    apply Frame.eq
    · change normalize (P.sample 0 - P.apex) = normalize (Q.sample 0 - Q.apex)
      rw [a,c]
    · change normalize (transverse (P.sample 0 - P.apex) (P.pivot-P.apex)) =
        normalize (transverse (Q.sample 0 - Q.apex) (Q.pivot-Q.apex))
      rw [a,b,c]
  rw [Pose.carry,h,a,Frame.recover,add_comm,sub_add_cancel]

theorem Matches.fixed (h : Matches C.pose D.pose E) (x : Point) :
    (C.back E).pose.carry D.pose x = x := by
  apply carry_fixed
  · change source E C.pose.apex = D.pose.apex
    rw [← h.apex,source_cancel]
  · change source E C.pose.pivot = D.pose.pivot
    rw [← h.pivot,source_cancel]
  · change source E (C.pose.sample 0) = D.pose.sample 0
    rw [← h.head,source_cancel]

theorem Matches.by_root (k : transport E (D.face 0) = C.face 0) :
    Matches C.pose D.pose E :=
  ⟨congrArg Face.apex k,congrArg Face.lo k,congrArg Face.hi k⟩

#print axioms Matches.fixed
end TriangleTree.Blade
