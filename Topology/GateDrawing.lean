import SurfaceDrawChart
import SurfaceGate
import GateInside

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


open ContinuousBlooming.Drawings.Integer
variable {α : Type} [Fintype α] {D : Data α} {i j : α} {x y : Point}

namespace Cells

omit [Fintype α] in
theorem is_stored (h : IsCorner (polygon D i) x) : x ∈ Gate.corners D i := by
  change x ∈ (↑(Gate.corners D i) : Set Point)
  rw [corner_set]
  exact SparseSides.extremal_mem h

variable (H : Cells D)
include H

theorem member (a : Node D) (ha : a.val ∈ polygon D i) :
    a.val ∈ Gate.corners D i := by
  obtain ⟨j,_,hx⟩ := Finset.mem_biUnion.mp a.property
  by_cases e : j = i
  · exact e ▸ hx
  have h := H.corner hx
  have b : a.val ∈ polygon D j ∩ polygon D i := ⟨h.1,ha⟩
  rcases (H.meet j i e).2.2 with ne|⟨p,eq,_,k⟩|⟨p,q,_,eq,l,r,u,v,_⟩
  · rw [ne] at b
    contradiction
  · rw [eq,mem_singleton_iff] at b
    rw [b]; exact is_stored k
  rw [eq] at b
  rcases extreme_edge h b l.1 r.1 with f|f
  · rw [f]; exact is_stored u
  · rw [f]; exact is_stored v

theorem marked {a b : Node D} (e : joint D i j) (v : a ≠ b)
    (ac : a.val ∈ common D i j) (bc : b.val ∈ common D i j) :
    sides (joint D) (incident D) (SurfaceExact.edge e) = {a,b} := by
  have pair := (H.side e ac bc (fun h => v (Subtype.ext h))).2
  ext p
  rw [sides_edge]
  change p.val ∈ Gate.corners D i ∧ p.val ∈ Gate.corners D j ↔ _
  rw [← Finset.mem_inter,← common,pair,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_insert,Finset.mem_singleton]
  simp only [Subtype.ext_iff]

theorem reaches {p : Point} (hi : p ∈ polygon D i) (hj : p ∈ polygon D j) (ne : i ≠ j) :
    ∃ e : Edge (joint D), i ∈ ends (joint D) e ∧
      ∃ a b : Node D, a ≠ b ∧ sides (joint D) (incident D) e = {a,b} ∧
        ∃ t ∈ Icc (0:ℝ) 1, mix a.val b.val t = p := by
  have part : p ∈ polygon D i ∩ polygon D j := ⟨hi,hj⟩
  rcases (H.meet i j ne).2.2 with h|⟨x,r,w,_⟩|⟨x,y,xy,r,k,l,u,v,_⟩
  · rw [h] at part
    contradiction
  · rw [r,mem_singleton_iff] at part
    subst p
    have cx := is_stored w
    obtain ⟨m,hm,_⟩ := Finset.one_lt_card.mp
      (show 1 < (Gate.star D i x).card by rw [H.closed.twice i x cx]; decide)
    obtain ⟨e,k⟩ := (Finset.mem_filter.mp hm).2
    have h : x ∈ common D i m := Finset.mem_inter.mpr ⟨cx,k⟩
    obtain ⟨y,hy,xy,_⟩ := H.other e h
    let a : Node D := ⟨x,listed cx⟩
    let b : Node D := ⟨y,listed (Finset.mem_inter.mp hy).1⟩
    have n : a ≠ b := fun z => xy (congrArg Subtype.val z)
    exact ⟨SurfaceExact.edge e,by simp [ends_edge],a,b,n,H.marked e n h hy,
      0,⟨le_rfl,zero_le_one⟩,mix_zero _ _⟩
  rw [r] at part
  obtain ⟨t,ht,rfl⟩ := part
  have hx : x ∈ common D i j := Finset.mem_inter.mpr ⟨is_stored k,is_stored u⟩
  have hy : y ∈ common D i j := Finset.mem_inter.mpr ⟨is_stored l,is_stored v⟩
  have e : joint D i j := ⟨ne,Finset.one_lt_card.mpr ⟨x,hx,y,hy,xy⟩⟩
  let a : Node D := ⟨x,listed (is_stored k)⟩
  let b : Node D := ⟨y,listed (is_stored l)⟩
  have n : a ≠ b := fun z => xy (congrArg Subtype.val z)
  exact ⟨SurfaceExact.edge e,by simp [ends_edge],a,b,n,H.marked e n hx hy,t,ht,rfl⟩

theorem recognizes (e : Edge (joint D)) (a b : Node D) (n : a ≠ b)
    (pair : sides (joint D) (incident D) e = {a,b}) (i : α)
    (ap : a.val ∈ polygon D i) (bp : b.val ∈ polygon D i) : i ∈ ends (joint D) e := by
  obtain ⟨_,j,k,d,rfl⟩ := e
  change sides (joint D) (incident D) (SurfaceExact.edge d) = {a,b} at pair
  have ah : a ∈ sides (joint D) (incident D) (SurfaceExact.edge d) := by rw [pair]; simp
  have bh : b ∈ sides (joint D) (incident D) (SurfaceExact.edge d) := by rw [pair]; simp
  have ac : a.val ∈ common D j k := Finset.mem_inter.mpr ((sides_edge d a).mp ah)
  have bc : b.val ∈ common D j k := Finset.mem_inter.mpr ((sides_edge d b).mp bh)
  have neq : a.val ≠ b.val := fun z => n (Subtype.ext z)
  change i ∈ ({j,k} : Finset α)
  rw [Finset.mem_insert,Finset.mem_singleton]
  by_cases h : i = j
  · exact Or.inl h
  have ai : a.val ∈ common D j i := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp ac).1,H.member a ap⟩
  have bi : b.val ∈ common D j i := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp bc).1,H.member b bp⟩
  have ji : joint D j i := ⟨Ne.symm h,Finset.one_lt_card.mpr ⟨_,ai,_,bi,neq⟩⟩
  exact Or.inr (H.closed.pairs j i k ji d
    ((H.side ji ai bi neq).2.trans (H.side d ac bc neq).2.symm))

def drawing (L : Links D) (N : Net D) :
    Drawing (sides (joint D) (incident D)) (ends (joint D)) where
  atlas := H.core L N
  vertex := Subtype.val
  face := polygon D
  injective := Subtype.val_injective
  corners := fun e x f hx hf => (H.corner ((Finset.mem_filter.mp hx).2 f hf)).1
  compact i := ((D i).finite_toSet.image Prod.fst).isCompact_convexHull ℝ
  convex _ := convex_convexHull .. 
  extreme := fun _ x h => (H.corner (H.member x h)).2
  apart := fun i j n sub => (H.meet i j n).1.1.2 (fun _ h => ⟨h,sub h⟩)
  meet := fun i j n y hy z hz t ht h =>
    have p := (H.meet i j n).1.2.2 y hy z hz t ht
      ⟨(convex_convexHull ℝ _) hy hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t),h⟩
    ⟨p.1.2,p.2.2⟩
  extend := fun i _ h ex _ ha => extend (H.cell i).1 h ((H.single_iff_inside h).mp ex) ha
  touched := by
    intro i j ne p hi hj
    obtain ⟨e,he,a,b,n,pair,h⟩ := H.reaches hi hj ne
    exact ⟨e,he,a,b,n,pair.trans (by ext; simp),h⟩
  identifies := by
    intro e a b h eq
    exact H.recognizes e a b h (eq.trans (by ext; simp))
  unique := Subtype.val_injective

def flag_chart (L : Links D) (N : Net D) :
    Chart (sides (joint D) (incident D)) (ends (joint D)) (⋃ i, polygon D i) :=
  (H.drawing L N).chart

end Cells
end SurfaceExact.Polygon
