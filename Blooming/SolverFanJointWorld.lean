import SolverFanJointMeasure
import FiniteDrawing

noncomputable section
namespace TriangleTree.Blade.Joint
open FiniteDrawing
open SaddleShell (Point ContactPolicy)
open Book.Spine (size)

abbrev Time := Set.Icc (0 : ℝ) 4
def zero : Time := ⟨0,by norm_num⟩
def four : Time := ⟨4,by norm_num⟩

variable {ι α : Type} {D : Data α} {r : ContactPolicy}
    {j : ι → α} {a b : ι → Face}

structure Corners (D : Data α) (j : ι → α) (a b : ι → Face) : Prop where
  distinct : Function.Injective j
  apex : ∀ i, ((a i).apex,(b i).apex) ∈ D (j i)
  lo : ∀ i, ((a i).lo,(b i).lo) ∈ D (j i)
  hi : ∀ i, ((a i).hi,(b i).hi) ∈ D (j i)
  proper : ∀ i, 0 < size (a i)

def World (M : Motion D r) (j : ι → α) (a : ι → Face) (x : Time) (i : ι) : Face :=
  ⟨M.send (j i) (a i).apex x, M.send (j i) (a i).lo x, M.send (j i) (a i).hi x⟩

theorem in_polygon {d : α} {p q : Point} (h : (p,q) ∈ D d) : p ∈ polygon D d :=
  subset_convexHull ℝ _ ⟨(p,q),h,rfl⟩

namespace Corners
variable (h : Corners D j a b) (M : Motion D r)
include h

theorem start (i : ι) : World M j a zero i = a i := by
  change Face.mk (M.send (j i) (a i).apex 0)
    (M.send (j i) (a i).lo 0) (M.send (j i) (a i).hi 0) = _
  rw [M.start _ _ (in_polygon (h.apex i)), M.start _ _ (in_polygon (h.lo i)),
    M.start _ _ (in_polygon (h.hi i))]

theorem finish (i : ι) : World M j a four i = b i := by
  have A : M.send (j i) (a i).apex 4 = (b i).apex := M.finish _ _ (h.apex i)
  have L : M.send (j i) (a i).lo 4 = (b i).lo := M.finish _ _ (h.lo i)
  have H : M.send (j i) (a i).hi 4 = (b i).hi := M.finish _ _ (h.hi i)
  change Face.mk (M.send (j i) (a i).apex 4)
    (M.send (j i) (a i).lo 4) (M.send (j i) (a i).hi 4) = _
  rw [A,L,H]

theorem lengths (x : Time) (i : ι) : SameLengths (World M j a x i) (a i) := by
  have f := M.rigid (j i)
  have p := in_polygon (h.apex i)
  have q := in_polygon (h.lo i)
  have s := in_polygon (h.hi i)
  exact ⟨f _ s _ p x x.property,f _ s _ q x x.property,f _ q _ p x x.property⟩

theorem moving (i : ι) : Book.Spine.Moving fun x => World M j a x i := by
  have c {p q : Point} (u : (p,q) ∈ D (j i)) : Continuous fun x : Time => M.send (j i) p x :=
    (M.continuous _ _ (in_polygon u)).comp continuous_subtypeVal
  refine ⟨c (h.lo i), c (h.hi i), c (h.apex i),fun x => ?_⟩
  rw [(h.lengths M x i).size_eq]
  exact h.proper i

end Corners
end TriangleTree.Blade.Joint
