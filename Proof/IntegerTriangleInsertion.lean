import IntegerTriangleLedger

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.TrianglePair

def base (t : Piece I) (P : Points I) (a b c d : V) : Boundary :=
  let x := firstID I t
  let y := secondID I t
  let l := firstCover I t
  ⟨P (l,x),P (l,y),P (!l,x),P (!l,y),a,b,c,d⟩

def addPair (t : Piece I) (P : Points I) (C : Boundary) (z : Request) : Points I :=
  fun e => if e.2 = pick I t then
    if e.1 = firstCover I t then (TrianglePair.front C z).point else (TrianglePair.back C z).point
    else P e

theorem unaffected {t : Piece I} {P : Points I} {C : Boundary} {z : Request}
    {e : Site I} (h : e.2 ≠ pick I t) : addPair I t P C z e = P e := by
  rw [addPair,ite_eq_right h]

theorem next_record (t : Piece I) (P : Points I) (a b c d : V) (z : Request)
    (h : (base I t P a b c d).Valid) (k : Certified (base I t P a b c d) z) :
    Record I (addPair I t P (base I t P a b c d) z) (tag I t) := by
  let l := firstCover I t
  let x := firstID I t
  let y := secondID I t
  let g := pick I t
  let C := base I t P a b c d
  let Q := addPair I t P C z
  obtain ⟨_,r,s,ids⟩ := card I t
  have x₁ : Q (l,x) = C.a := unaffected I r
  have x₂ : Q (!l,x) = C.c := unaffected I r
  have y₁ : Q (l,y) = C.b := unaffected I s
  have y₂ : Q (!l,y) = C.d := unaffected I s
  have g₁ : Q (l,g) = (TrianglePair.front C z).point := by simp [Q,addPair,l,g]
  have g₂ : Q (!l,g) = (TrianglePair.back C z).point := by simp [Q,addPair,l,g]
  change Cover.ids I (tag I t) = {x,y,g} at ids
  change Record I Q _
  refine ⟨?_,?_,?_⟩
  · intro m
    rw [ids]
    rcases (show m = l ∨ m = !l from by cases m <;> cases l <;> decide) with rfl|rfl
    · apply triangle_plane (n:=(TrianglePair.front C z).base.1)
      rw [x₁,y₁,g₁]
      exact k.frontFace
    apply triangle_plane (n:=(TrianglePair.back C z).base.1)
    rw [x₂,y₂,g₂]
    exact k.backFace
  · rw [ids]
    rintro _ (rfl|rfl|rfl)
    · apply twins_of I (b:=l) (n:=b)
      rw [x₁,x₂]
      exact h.left
    · apply twins_of I (b:=l) (n:=c)
      rw [y₁,y₂]
      exact h.right
    apply twins_of I (b:=l) (n:=(TrianglePair.back C z).left.1)
    rw [g₁,g₂]
    exact k.farA.last
  intro w eq _
  have e : w = t := (numbering I).symm.injective eq
  subst w
  rw [ids]
  rintro _ (rfl|rfl|rfl) ne
  · refine ⟨triangle_plane (n:=(TrianglePair.front C z).left.1) ?_,
      triangle_plane (n:=(TrianglePair.back C z).left.1) ?_⟩
    · change TrianglePair.Face (Q (l,x)) (Q (!l,x)) (Q (l,g)) _
      rw [x₁,x₂,g₁]
      exact k.nearA
    change TrianglePair.Face (Q (!l,x)) (Q (l,g)) (Q (!l,g)) _
    rw [x₂,g₁,g₂]
    exact k.farA
  · refine ⟨triangle_plane (n:=(TrianglePair.front C z).right.1) ?_,
      triangle_plane (n:=(TrianglePair.back C z).right.1) ?_⟩
    · change TrianglePair.Face (Q (l,y)) (Q (!l,y)) (Q (l,g)) _
      rw [y₁,y₂,g₁]
      exact k.nearB
    change TrianglePair.Face (Q (!l,y)) (Q (l,g)) (Q (!l,g)) _
    rw [y₂,g₁,g₂]
    exact k.farB
  exact (ne rfl).elim

theorem adjacent (t : Piece I) (P : Points I) (h : localStep I t)
    (m : Record I P ((half I).parent (tag I t))) :
    ∃ a b c d, (base I t P a b c d).Valid := by
  obtain ⟨x,y⟩ := inherited I t h
  let l := firstCover I t
  obtain ⟨a,f⟩ := m.panel l
  obtain ⟨d,g⟩ := m.panel (!l)
  obtain ⟨b,u⟩ := m.transverse _ x l
  obtain ⟨c,v⟩ := m.transverse _ y l
  exact ⟨a,b,c,d,f _ x _ y,u,v,g _ x _ y⟩

#print axioms next_record
#print axioms adjacent

end TriangleTree.Book.Jacket.Repaired
end
