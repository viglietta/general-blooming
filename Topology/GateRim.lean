import GateCone
import WeldValidShape

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


open SaddleShell.DividerMotion ContinuousBlooming.Drawings.Integer
variable {α : Type} [Fintype α] {D : Data α} {i j k : α} {a b : Point}

structure LocalClosed (D : Data α) : Prop where
  twice : ∀ i, ∀ p ∈ corners D i, (Gate.star D i p).card = 2
  pairs : ∀ i j k, joint D i j → joint D i k → common D i j = common D i k → j = k

theorem LocalClosed.of_sphere (h : Sphere D) : LocalClosed D := ⟨h.twice, h.pairs⟩

structure Cells (D : Data α) : Prop where
  cell : ∀ i, localCell D i
  meet : ∀ i j, i ≠ j → CommonFace (polygon D i) (polygon D j)
  closed : LocalClosed D

def Next (D : Data α) (i : α) (x y : Point) :=
  ∃ j, joint D i j ∧ x ∈ common D i j ∧ y ∈ common D i j

omit [Fintype α] in
theorem Next.symm (h : Next D i a b) : Next D i b a := by
  obtain ⟨j,u,v,w⟩ := h
  exact ⟨j,u,w,v⟩

namespace Cells
variable (H : Cells D)
include H

theorem corner (h : a ∈ corners D i) : IsCorner (polygon D i) a := by
  apply (H.cell i).2.2.1
  rwa [←corner_set]

theorem side (e : joint D i j) (u : a ∈ common D i j) (v : b ∈ common D i j)
    (n : a ≠ b) : ProperFace (polygon D i) (edge a b) ∧ common D i j = {a,b} := by
  have ha := H.corner (Finset.mem_inter.mp u).1
  have hb := H.corner (Finset.mem_inter.mp v).1
  have eq := edge_of_two (H.meet i j e.1) n ha hb
    (H.corner (Finset.mem_inter.mp u).2).1 (H.corner (Finset.mem_inter.mp v).2).1
  refine ⟨eq ▸ (H.meet i j e.1).1,?_⟩
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro m
    have h := Finset.mem_inter.mp m
    apply extreme_edge (H.corner h.1) _ ha.1 hb.1
    rw [← eq]
    exact ⟨(H.corner h.1).1,(H.corner h.2).1⟩
  rintro (rfl|rfl) <;> assumption

theorem other (e : joint D i j) (u : a ∈ common D i j) :
    ∃ b ∈ common D i j, a ≠ b ∧ ProperFace (polygon D i) (edge a b) ∧
      common D i j = {a,b} := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (common D i j).card from e.2)
  by_cases h : a = x
  · have n : a ≠ y := h.symm ▸ ne
    exact ⟨y,hy,n,H.side e u hy n⟩
  exact ⟨x,hx,h,H.side e u hx h⟩

theorem optimum (ha : a ∈ corners D i) (z : Point)
    (opt : ∀ y, Next D i a y → dot3 z y ≤ dot3 z a) :
    ∀ w ∈ polygon D i, dot3 z w ≤ dot3 z a := by
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (star D i a).card by rw [H.closed.twice i a ha]; decide)
  obtain ⟨e,l⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨f,r⟩ := (Finset.mem_filter.mp hk).2
  have m : a ∈ common D i j := Finset.mem_inter.mpr ⟨ha,l⟩
  have n : a ∈ common D i k := Finset.mem_inter.mpr ⟨ha,r⟩
  obtain ⟨b,hb,ab,t,s⟩ := H.other e m
  obtain ⟨c,hc,ac,g,v⟩ := H.other f n
  have bc : b ≠ c := by
    rintro rfl
    exact ne (H.closed.pairs _ _ _ e f (s.trans v.symm))
  exact fun _ hw => local_max (H.cell i).1 (convex_convexHull ..)
    (H.corner ha) (H.corner (Finset.mem_inter.mp hb).1) (H.corner (Finset.mem_inter.mp hc).1)
    ab ac bc t g z (opt b ⟨j,e,m,hb⟩) (opt c ⟨k,f,n,hc⟩) hw

theorem boundary (i : α) (p : Point) (hp : p ∈ corners D i)
    (q : Point) (hq : q ∈ corners D i) : ReflTransGen (Next D i) p q := by
  obtain ⟨z,hz,high⟩ := Finset.exists_max_image (corners D i) (fun w => dot3 w w) ⟨p,hp⟩
  have reach (x : Point) (hx : x ∈ corners D i) : ReflTransGen (Next D i) x z := by
    let A := (corners D i).filter (ReflTransGen (Next D i) x)
    have m : x ∈ A := Finset.mem_filter.mpr ⟨hx,.refl⟩
    obtain ⟨a,ha,maximal⟩ := Finset.exists_max_image A (dot3 z) ⟨x,m⟩
    obtain ⟨ca,ra⟩ := Finset.mem_filter.mp ha
    have opt : ∀ y, Next D i a y → dot3 z y ≤ dot3 z a := by
      intro y hy
      apply maximal
      refine Finset.mem_filter.mpr ⟨?_,ra.tail hy⟩
      obtain ⟨j,_,_,t⟩ := hy
      exact (Finset.mem_inter.mp t).1
    have eq := extremal z a (H.optimum ca z opt z (H.corner hz).1) (high a ca)
    exact eq ▸ ra
  have rev {u v : Point} (r : ReflTransGen (Next D i) u v) : ReflTransGen (Next D i) v u := by
    induction r with
    | refl => exact .refl
    | tail _ s ih => exact ih.head s.symm
  exact (reach p hp).trans (rev (reach q hq))

end Cells

theorem of_local (s : Surface D) (t : LocalClosed D) : Cells D :=
  ⟨fun i => ⟨s.planar i,s.three i,s.extreme i,s.rigid i⟩,s.exactJoint,t⟩

theorem of_gate (s : Surface D) (t : Sphere D) : Cells D :=
  of_local s (.of_sphere t)

theorem of_welded {g : File} (s : Welded.Valid g) : Cells (Triangles.solid g) :=
  ⟨s.cells,s.exactJoint,.of_sphere s.closed⟩

end SurfaceExact.Polygon
