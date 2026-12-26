import SolverBookReaderDiagram
import SolverBookDevelopPassage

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

structure Rows (D : Diagram P) (p : α → Point) (f : ι → Face) : Prop where
  reads : ∀ i c, Corner.get c (f i) = p (D.id i c)
  proper : ∀ i, 0 < Spine.size (f i)

namespace Rows
variable (b : Rows D p f)
include b

theorem named (i : ι) : vertices (f i) = p '' P.corners i := by
  rw [D.names]
  ext x
  constructor
  · have e : ∀ c : Corner, c.get (f i) ∈ p '' range (D.id i) :=
      fun c => ⟨D.id i c,⟨c,rfl⟩,(b.reads i c).symm⟩
    rintro (rfl|rfl|rfl)
    · exact e .apex
    · exact e .lo
    exact e .hi
  rintro ⟨_,⟨c,rfl⟩,rfl⟩
  rw [← b.reads]
  cases c <;> simp [vertices,Corner.get]

def linkage (b : Rows D p f) : Linkage P.toRooted where
  upper i := sort (D.upper i) (f (base P.toRooted i))
  lower i := sort (D.lower i) (f i)
  joints i := by
    refine ⟨by rw [sorted_size]; exact b.proper _,by rw [sorted_size]; exact b.proper _,?_,?_⟩
    · exact (b.reads _ _).trans ((congrArg p (D.paired i).1).trans (b.reads _ _).symm)
    exact (b.reads _ _).trans ((congrArg p (D.paired i).2).trans (b.reads _ _).symm)

theorem retained (h : i ≠ P.root) (y : Point) :
    (y = (b.linkage.upper i).lo ∨ y = (b.linkage.upper i).hi) ↔
      ∃ x ∈ P.corners i ∩ P.corners (P.parent i), p x = y := by
  rw [← (b.linkage.joints i).lo,← (b.linkage.joints i).hi]
  change (y = (D.lower i .lo).get (f i) ∨ y = (D.lower i .hi).get (f i)) ↔ _
  rw [b.reads,b.reads]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨_,(D.pin h _).mpr (.inl rfl),rfl⟩
    exact ⟨_,(D.pin h _).mpr (.inr rfl),rfl⟩
  rintro ⟨x,e,rfl⟩
  exact (D.pin h x).mp e |>.imp (congrArg p) (congrArg p)

theorem marked : Marked P b.linkage p D.home f where
  edge _i h x e := (b.retained h _).mpr ⟨x,e,rfl⟩
  incident x := (D.uses x).choose_spec
  names := b.named

theorem course {U : Type} [TopologicalSpace U] {s : U} {Q : ι → U → Placement}
    (c : ∀ i, ContinuousAtPoints (Q i)) (a : ∀ i r, (Q i s).f r = r)
    (h : ∀ i, i ≠ P.root → ∀ t x, x ∈ P.corners i ∩ P.corners (P.parent i) →
      (Q (P.parent i) t).f (p x) = (Q i t).f (p x)) :
    Course b.linkage s Q := by
  refine ⟨c,a,?_⟩
  intro i e t y l
  obtain ⟨x,w,rfl⟩ := (b.retained e y).mp l
  exact h i e t x w

variable {A B E δ : ℝ}
open Blade.Joint.Error (Close)

theorem fit (w : ∀ i, Close (p i) B) (m : ∀ i, E ≤ radius (normal (f i)))
    (u : ∀ i c d, c ≠ d → A ≤ radius (Corner.get c (f i) - Corner.get d (f i)))
    (i : ι) (a : Twist) : Fit (sort a (f i)) A E B := by
  have z (c : Corner) : Close ((a c).get (f i)) B := by rw [b.reads]; exact w _
  refine ⟨u i (a .lo) (a .hi) (a.injective.ne (by intro e; cases e)),?_,z .apex,z .lo,z .hi⟩
  change E ≤ Real.sqrt (Spine.size (sort a (f i)))
  rw [sorted_size]
  exact m i

theorem change (k : Rows D q g) (l : ∀ x, dist (q x) (p x) ≤ δ) (i : ι) (a : Twist) :
    Change (sort a (f i)) (sort a (g i)) δ := by
  have r (c : Corner) : dist ((a c).get (g i)) ((a c).get (f i)) ≤ δ := by
    rw [b.reads,k.reads]
    exact l _
  exact ⟨r .apex,r .lo,r .hi⟩

theorem tolerance (k : Rows D q g) (l : ∀ x, dist (q x) (p x) ≤ δ)
    (a : 0 < A) (e : 0 < E) (r : 2*δ ≤ B)
    (w : ∀ i, Close (p i) B) (m : ∀ i, E ≤ radius (normal (f i)))
    (u : ∀ i c d, c ≠ d → A ≤ radius (Corner.get c (f i) - Corner.get d (f i))) :
    Tolerance b.linkage k.linkage A E B δ :=
  ⟨a,e,r,fun i => b.fit w m u (base P.toRooted i) (D.upper i),
    fun i => b.fit w m u i (D.lower i),
    fun i => b.change k l (base P.toRooted i) (D.upper i),
    fun i => b.change k l i (D.lower i)⟩

#print axioms marked
#print axioms tolerance
end Rows
end Reader
end TriangleTree.Book.Development
