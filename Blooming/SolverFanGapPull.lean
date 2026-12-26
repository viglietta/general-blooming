import SolverFanGapPacket

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest constrained nonneg negative)
variable {α β : Type} {p : α → Point} {s t : Set α} {x y : Point}

namespace Packet

theorem pull {e : β → α} {u : Set β} (a : Packet p x (e '' u))
    (i : Function.Injective e) : Packet (p ∘ e) x u := by
  have k : ∀ v : Set β, hull p (e '' v) = hull (p ∘ e) v := by
    intro v
    rw [hull,hull,image_image]
    rfl
  refine ⟨(k u).subset a.at_hull,?_⟩
  intro v h w j r
  obtain ⟨l,y,t⟩ := a.minimal _ (image_mono h) ((k v).symm.subset w) (mem_image_of_mem e r)
  exact i t ▸ y

theorem lift {e : β → α} {u : Set β} (a : Packet p x s)
    (i : Function.Injective e) (m : s ⊆ e '' u) :
    ∃ v ⊆ u, e '' v = s ∧ Packet (p ∘ e) x v := by
  let v := {j ∈ u | e j ∈ s}
  have r : e '' v = s := by
    ext l
    constructor
    · rintro ⟨j,h,rfl⟩
      exact h.2
    intro h
    obtain ⟨j,f,rfl⟩ := m h
    exact ⟨j,⟨f,h⟩,rfl⟩
  exact ⟨v,fun _ h => h.1,r,Packet.pull (r.symm ▸ a) i⟩

theorem same (a : Packet p x s) {q : α → Point}
    (e : ∀ i ∈ s, p i = q i) : Packet q x s := by
  have w (t : Set α) (l : t ⊆ s) : hull p t = hull q t :=
    congrArg (convexHull ℝ) (Set.EqOn.image_eq (fun i h => e i (l h)))
  exact ⟨(w s Subset.rfl).subset a.at_hull,
    fun t l m => a.minimal t l ((w t l).symm.subset m)⟩

theorem affine {f : Point → Point} (b : Fill.Blend f)
    (a : Packet (f ∘ p) x s) : ∃ y, f y = x ∧ Packet p y s := by
  have e (t : Set α) : f '' hull p t = hull (f ∘ p) t := by
    rw [hull,hull,b.hull,image_image]
    rfl
  obtain ⟨y,h,rfl⟩ := (e s).symm.subset a.at_hull
  exact ⟨y,rfl,h,fun t l m => a.minimal t l ((e t).subset (mem_image_of_mem f m))⟩

#print axioms pull
#print axioms same
end Packet
end Quilt
end TriangleTree.Book.Jacket
