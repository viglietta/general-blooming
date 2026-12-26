import SolverFanJointLift

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement volume)
open SaddleShell.Crease (sub3)
open Book.Spine (ip wedge)
open Crossing (transport)

private theorem triple (x y z : Point) : ip (wedge x y) z = volume x y z := by
  unfold ip wedge volume
  ring

theorem placed_triple (E : Placement) (a b c o : Point) :
    ip (wedge (E.f a - E.f o) (E.f b - E.f o)) (E.f c - E.f o) ^ 2 =
    ip (wedge (a - o) (b - o)) (c - o) ^ 2 := by
  rw [triple,triple]
  change volume (sub3 (E.f a) (E.f o)) (sub3 (E.f b) (E.f o))
    (sub3 (E.f c) (E.f o)) ^ 2 = volume (sub3 a o) (sub3 b o) (sub3 c o) ^ 2
  simp only [SaddleShell.Crease.gram,E.polarized]

theorem placed_pair (E : Placement) (a b c d o : Point) :
    ip (wedge (E.f a - E.f o) (E.f b - E.f o))
      (wedge (E.f c - E.f o) (E.f d - E.f o)) =
    ip (wedge (a-o) (b-o)) (wedge (c-o) (d-o)) := by
  have eq (x y : Point) : ip (E.f x - E.f o) (E.f y - E.f o) = ip (x-o) (y-o) :=
    E.polarized x y o
  simp only [Blade.gram,eq]

variable {m : ℕ} {P Q : Pose m} {C D : Chain m} {E : Placement}

theorem plane (p : Planar Q)
    (a : P.apex = E.f Q.apex) (b : P.pivot = E.f Q.pivot)
    (c : ∀ i, P.sample i = E.f (Q.sample i)) : Planar P := by
  constructor
  · intro i
    have h := placed_triple E Q.pivot (Q.sample 0) (Q.sample i) Q.apex
    rw [← a,← b,← c,← c] at h
    change ip P.normal (P.sample i-P.apex)^2 = ip Q.normal (Q.sample i-Q.apex)^2 at h
    rw [p.flat,zero_pow (by decide : 2 ≠ 0)] at h
    exact sq_eq_zero_iff.mp h
  intro i
  simp only [Pose.normal,a,b,c,placed_pair]
  exact p.oriented i

theorem transported (p : Planar D.pose) (h : ∀ i, C.face i = transport E (D.face i)) :
    Planar C.pose :=
  plane (E := E) p (congrArg Face.apex (h 0)) (congrArg Face.lo (h 0))
    (fun i => congrArg Face.hi (h i))

#print axioms transported
end TriangleTree.Blade.Joint
