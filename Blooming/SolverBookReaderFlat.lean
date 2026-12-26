import SolverBookReaderLink
import SolverBookReaderOpposite

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint (Corner)
open FanSample.Deck (vertices)
open Set (range)
namespace Reader

open Diagram (base)
variable {D : Diagram P} {p q : α → Point} {f g : ι → Face}

theorem Diagram.child_apex (D : Diagram P) (h : i ≠ P.root) :
    D.id i (D.lower i .apex) ∉ P.corners (P.parent i) := by
  have m := P.drops i h
  have w := P.fresh i h _ (fun k => Nat.ne_of_lt m (congrArg P.rank k)) m.le
  have a := D.fresh i h
  rw [D.names] at a
  obtain ⟨c,l⟩ := a
  obtain ⟨(_|_|_),rfl⟩ := (D.lower i).surjective c
  · rwa [l]
  · exact (w ((D.pin h _).mpr (.inl l.symm)).2).elim
  exact (w ((D.pin h _).mpr (.inr l.symm)).2).elim

variable [Fintype α] {U : Type}
    {Q : ι → U → Placement} {t : U} {d : ℝ}
    {r : α → Point}
open Spine (size ip area edge radial)
open Deform (Gap)

namespace Rows
variable (b : Rows D p f)
include b

theorem flat
    (locations : ∀ i x, x ∈ P.corners i → (Q i t).f (p x) = r x)
    (g : Gap (range P.corners) r d) (l : 0 < d)
    (n : Point) (c : ℝ) (nz : 0 < Spine.sq n) (plane : ∀ x, ip n (r x) = c) :
    Drive.Flat b.linkage Q t := by
  intro i h
  have hi : base P.toRooted i = P.parent i := ite_eq_right h
  have a (j : ι) (v : Corner) :
      (Q j t).f (v.get (f j)) = r (D.id j v) := by
    rw [b.reads]
    exact locations _ _ (D.corner _ _)
  have b₁ (v : Corner) :
      v.get (transport (Q (P.parent i) t) (b.linkage.upper i)) =
        r (D.id (base P.toRooted i) (D.upper i v)) := by
    rw [v.placed]
    change (Q (P.parent i) t).f (v.get (sort (D.upper i) (f (base P.toRooted i)))) = _
    rw [get_sort,hi]
    exact a _ _
  have b₂ (v : Corner) :
      v.get (transport (Q i t) (b.linkage.lower i)) = r (D.id i (D.lower i v)) := by
    rw [v.placed]
    change (Q i t).f (v.get (sort (D.lower i) (f i))) = _
    rw [get_sort]
    exact a _ _
  have z := D.corner (base P.toRooted i) (D.upper i .apex)
  have k : D.id (base P.toRooted i) (D.upper i .apex) ∈ P.corners (P.parent i) := by
    rw [← hi]; exact z
  refine Mass.opposite g l (s:=P.corners i) (t:=P.corners (P.parent i))
    ⟨i,rfl⟩ ⟨P.parent i,rfl⟩ (D.corner i (D.lower i .apex)) (D.child_apex h) k
    ((D.pin h _).mpr (.inl rfl)) ((D.pin h _).mpr (.inr rfl)) _ _
    (b₁ .apex) ((b₁ .lo).trans (congrArg r (D.paired i).1.symm))
    ((b₁ .hi).trans (congrArg r (D.paired i).2.symm)) (b₂ .apex) (b₂ .hi)
    ?_ n c nz (fun x _ => plane x)
  simp only [size,edge,radial,area,Spine.sq,transport,Blade.Joint.placed_pair]
  exact (b.linkage.joints i).first

#print axioms flat
end Rows
end Reader
end TriangleTree.Book.Development
