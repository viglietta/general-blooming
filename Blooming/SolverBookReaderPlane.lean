import SolverBookReaderLink
import SolverFanJointPlane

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

open Spine (edge radial ip turn opening)
open Blade (ip_swap ip_scale ip_sum)

def Plane (n : Point) (c : ℝ) (a : Face) : Prop := ∀ v : Corner, ip n (v.get a) = c

namespace Plane
variable {n : Point} {c : ℝ} {a t : Face} {E : Placement} {u : Twist}

theorem point_at (l : Plane n c a) (x : Weights) : ip n (a.atPoint x) = c := by
  have h (v : Corner) : ip (v.get a) n = c := (ip_swap _ _).trans (l v)
  have f : ip a.apex n = c := h .apex
  have g : ip a.lo n = c := h .lo
  have k : ip a.hi n = c := h .hi
  rw [ip_swap,Face.atPoint,ip_sum,ip_sum,ip_scale,ip_scale,ip_scale,f,g,k]
  ring

theorem carry (l : Plane n c (transport E a)) (h : Joint a t) :
    Plane n c (transport E h.result) := by
  have e : turn (edge a) (radial a) (h.result.apex - a.hi) = 0 := by
    have b := h.opened.1
    change turn (edge a) (radial a) (h.result.apex - h.result.hi) = 0 at b
    rwa [h.shared.2] at b
  obtain ⟨x,z⟩ := Blade.Joint.in_plane h.first e
  rintro (_|_|_)
  · change ip n (E.f h.result.apex) = _
    rw [z,← Crossing.placed]
    exact l.point_at x
  · change ip n (E.f h.result.lo) = _
    rw [h.shared.1]
    exact l .lo
  change ip n (E.f h.result.hi) = _
  rw [h.shared.2]
  exact l .hi

theorem rearrange (u : Twist) :
    Plane n c (transport E (sort u a)) ↔ Plane n c (transport E a) := by
  simp only [Plane,Corner.placed,get_sort]
  exact ⟨fun h v => by obtain ⟨w,rfl⟩ := u.surjective v; exact h w,fun h v => h _⟩

theorem initial (a : Face) : Plane (normal a) (ip (normal a) a.hi) a := by
  rintro (_|_|_) <;> simp [normal,ip,edge,radial,Spine.wedge,Corner.get] <;> ring

end Plane

namespace Rows
variable (b : Rows D p f)
include b

theorem in_plane (i : ι) :
    Plane (normal (f P.root)) (ip (normal (f P.root)) (f P.root).hi)
      (Address.terminal b.linkage f i) := by
  by_cases h : i = P.root
  · rw [h,Address.terminal,Linkage.root]
    exact Plane.initial _
  let E := b.linkage.placed b.linkage.goal b.linkage.finish (P.parent i)
  let n := normal (f P.root)
  let c := ip n (f P.root).hi
  have l : Plane n c (transport E (b.linkage.upper i)) := by
    change Plane n c (transport E (sort (D.upper i) (f (base P.toRooted i))))
    rw [Plane.rearrange,base,ite_eq_right h]
    exact in_plane (P.parent i)
  have m := l.carry (b.linkage.joints i)
  rw [Address.terminal,Linkage.parent _ _ h,← Plane.rearrange (D.lower i)]
  exact m
termination_by P.rank i
decreasing_by exact P.drops i h

theorem planar :
    ∃ n c, 0 < Spine.sq n ∧ ∀ i v, ip n (Corner.get v (Address.terminal b.linkage f i)) = c :=
  ⟨normal (f P.root),_,b.proper P.root,fun i => b.in_plane i⟩

theorem developed (i : ι) (v : Corner) :
    v.get (Address.terminal b.linkage f i) =
    (b.linkage.placed b.linkage.goal b.linkage.finish (D.home (D.id i v))).f (p (D.id i v)) := by
  rw [Address.terminal,v.placed,b.reads]
  exact b.marked.toPins.agree b.linkage.finish (D.corner i v) (b.marked.incident _)

theorem correspondence {v w : Corner} (e : D.id i v = D.id j w) :
    v.get (Address.terminal b.linkage f i) = w.get (Address.terminal b.linkage f j) := by
  rw [b.developed,b.developed,e]

#print axioms planar
#print axioms correspondence
end Rows
end Reader
end TriangleTree.Book.Development
