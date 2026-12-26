import SolverFanPivot
import SolverFanPlanar

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point sqDist)
open Book.Spine (area size square radial edge)

variable {m : ℕ}

structure Chain (m : ℕ) where
  face : Fin (m+1) → Face
  fixed : ∀ i, (face i).apex = (face 0).apex
  joined : ∀ i : Fin m, (face i.succ).lo = (face i.castSucc).hi
  proper : ∀ i, 0 < size (face i)

theorem corner_area (f : Face) : area (f.hi-f.apex) (f.lo-f.apex) = size f := by
  rw [size,area,area]
  have h : Book.Spine.wedge (f.hi-f.apex) (f.lo-f.apex) =
      Book.Spine.wedge (edge f) (radial f) := by
    ext <;> simp [Book.Spine.wedge,edge,radial] <;> ring
  rw [h]

namespace Chain
variable (C : Chain m)

def pose : Pose m where
  apex := (C.face 0).apex
  pivot := (C.face 0).lo
  sample i := (C.face i).hi
  nonzero i := by
    rw [← C.fixed i]
    have g := C.proper i
    rw [← corner_area,Book.Spine.lagrange] at g
    exact pos_of_mul_pos_left ((sq_nonneg _).trans_lt (sub_pos.mp g)) (Book.Spine.sq_ge _)
  genuine := by rw [corner_area]; exact C.proper 0

theorem root_eq : C.face 0 = ⟨C.pose.apex,C.pose.pivot,C.pose.sample 0⟩ := rfl

theorem pair (i : Fin m) :
    C.face i.succ = ⟨C.pose.apex,C.pose.sample i.castSucc,C.pose.sample i.succ⟩ := by
  change C.face i.succ =
    ⟨(C.face 0).apex,(C.face i.castSucc).hi,(C.face i.succ).hi⟩
  rw [← C.fixed i.succ,← C.joined i]

theorem isometric (D : Chain m)
    (u : ∀ i, sqDist (C.face i).hi (C.face i).apex = sqDist (D.face i).hi (D.face i).apex)
    (v : ∀ i, sqDist (C.face i).hi (C.face i).lo = sqDist (D.face i).hi (D.face i).lo)
    (w : sqDist (C.face 0).lo (C.face 0).apex = sqDist (D.face 0).lo (D.face 0).apex) :
    Isometric C.pose D.pose := by
  refine ⟨⟨?_,?_⟩,w,v 0⟩
  · intro i
    have g := u i
    rw [C.fixed i,D.fixed i] at g
    exact g
  · intro i
    have g := v i.succ
    rw [C.joined,D.joined] at g
    exact g

theorem moving {U : Type} [TopologicalSpace U] (F : U → Chain m)
    (a : ∀ i, Continuous fun x => ((F x).face i).apex)
    (l : ∀ i, Continuous fun x => ((F x).face i).lo)
    (h : ∀ i, Continuous fun x => ((F x).face i).hi) :
    Moving fun x => (F x).pose := ⟨a 0,l 0,h⟩

#print axioms pose
#print axioms isometric
#print axioms moving
end Chain
end TriangleTree.Blade
