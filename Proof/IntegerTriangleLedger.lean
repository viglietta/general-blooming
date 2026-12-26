import IntegerTriangleWalls
import IntegerTrianglePair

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

open SaddleMount.ExplicitNormal
open SaddleMount.TrianglePair

def firstID (t : Piece I) := pieceIDs I t .apex

def secondID (t : Piece I) :=
  pieceIDs I t (if slot I t = .hi then .lo else .hi)

theorem slots (t : Piece I) : slot I t = .hi ∨ slot I t = .lo := by
  rcases t with _|(i|j)
  · exact .inl rfl
  · cases i <;> first | exact .inl rfl | exact .inr rfl
  cases j <;> first | exact .inl rfl | exact .inr rfl

theorem card (t : Piece I) :
    firstID I t ≠ secondID I t ∧ firstID I t ≠ pick I t ∧ secondID I t ≠ pick I t ∧
    ids I (tag I t) = {firstID I t,secondID I t,pick I t} := by
  have f := faceIDs_inj I (tag I t)
  rw [face_tag] at f
  unfold firstID secondID pick
  refine ⟨f.ne ?_,f.ne ?_,f.ne ?_,?_⟩
  · split <;> intro h <;> cases h
  · rcases slots I t with h|h <;> rw [h] <;> intro a <;> cases a
  · rcases slots I t with h|h <;> rw [h] <;> simp
  rw [on_tag,words]
  ext x
  rcases slots I t with h|h <;> rw [h] <;>
    simp only [ite_true,show (Corner.lo = Corner.hi) = False from by simp,ite_false,
      mem_insert_iff,mem_singleton_iff,mem_range] <;> constructor
  all_goals first
    | (rintro ⟨(_|_|_),rfl⟩ <;> simp)
    | (rintro (rfl|rfl|rfl) <;> exact ⟨_,rfl⟩)

theorem inherited (t : Piece I) (h : localStep I t) :
    let P := half I
    let i := tag I t
    firstID I t ∈ P.corners (P.parent i) ∧ secondID I t ∈ P.corners (P.parent i) := by
  intro P i
  obtain ⟨e,l,r,w⟩ := card I t
  obtain ⟨nr,u,_⟩ := fresh I t h
  have a : firstID I t ∈ ids I (tag I t) := by rw [w]; exact .inl rfl
  have b : secondID I t ∈ ids I (tag I t) := by rw [w]; exact .inr (.inl rfl)
  exact ⟨P.old _ nr _ a (l.trans_eq u),P.old _ nr _ b (r.trans_eq u)⟩

def OnPlane {α : Type} (F : α → V) (s : Set α) : Prop :=
  ∃ n : V, ∀ a ∈ s, ∀ b ∈ s, Seed (F a) (F b) n

theorem triangle_plane {α : Type} {F : α → V} {a b c : α} {n : V}
    (h : SaddleMount.TrianglePair.Face (F a) (F b) (F c) n) : OnPlane F {a,b,c} := by
  have k (i) (e : i ∈ ({a,b,c} : Set _)) : dot (F a) n = dot (F i) n := by
    rcases e with rfl|rfl|rfl
    · rfl
    · exact h.1.2
    exact h.2.2
  exact ⟨n,fun i u j v => ⟨h.1.1,(k i u).symm.trans (k j v)⟩⟩

abbrev Points := Site I → V

def twins (P : Points I) (x : Identifier I) :=
  ∀ b : Bool, ∃ n : V, Seed (P (b,x)) (P (!b,x)) n

def sideNormals (P : Points I) (x y : Identifier I) (b : Bool) :=
  OnPlane P (near x y b) ∧ OnPlane P (far x y b)

structure Record (P : Points I) (i : Tag I) : Prop where
  panel : ∀ b : Bool, OnPlane (fun x => P (b,x)) (ids I i)
  transverse : ∀ x ∈ ids I i, twins I P x
  walls : ∀ t, tag I t = i → localStep I t → ∀ x ∈ ids I i, x ≠ pick I t →
    sideNormals I P x (pick I t) (firstCover I t)

theorem twins_of {P : Points I} {x : Identifier I} {b : Bool} {n : V}
    (h : Seed (P (b,x)) (P (!b,x)) n) : twins I P x := by
  intro d
  rcases (show d = b ∨ d = !b from by cases d <;> cases b <;> decide) with rfl|rfl
  · exact ⟨n,h⟩
  rw [Bool.not_not]
  exact ⟨n,h.1,h.2.symm⟩

theorem surface {P : Points I} (all : ∀ i, Record I P i) (w : Skin I) :
    OnPlane P (range (sewn I w)) := by
  have ends (t : Tag I) (b : Bool) :
      OnPlane P (range (sewn I (if b then Rim.bottom t else Rim.top t))) := by
    rw [cover_face]
    obtain ⟨n,h⟩ := (all t).panel b
    refine ⟨n,?_⟩
    rintro _ ⟨x,e,rfl⟩ _ ⟨y,g,rfl⟩
    exact h _ e _ g
  have strip (p : Wall I) (j : Fin 2) : OnPlane P (range (sewn I (wall I p j))) := by
    let t := owner I p
    have q := old_new I p
    have g : older I p ≠ pick I t := by
      intro z
      exact q.2.2.1 (z ▸ q.2.2.2.2)
    obtain ⟨l,r⟩ := (all (tag I t)).walls t rfl (active I p) _ q.2.2.2.1 g
    rcases assigned I p j with h|h <;> rw [h]
    · exact l
    exact r
  rcases w with ((i|j)|i)|⟨p,j⟩
  · exact ends i false
  · exact strip none j
  · exact ends i true
  exact strip (some p) j

#print axioms inherited
#print axioms surface

theorem OnPlane.congr {α : Type} {P Q : α → V} {s : Set α}
    (h : OnPlane P s) (e : ∀ i ∈ s, Q i = P i) : OnPlane Q s := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,fun i x j y => ?_⟩
  rw [e i x,e j y]
  exact h i x j y

theorem Record.transport {P Q : Points I} {i : Tag I}
    (h : Record I P i) (e : ∀ x ∈ ids I i, ∀ b, Q (b,x) = P (b,x)) :
    Record I Q i := by
  refine ⟨fun b => (h.panel b).congr (fun x k => e x k b),?_,?_⟩
  · intro x k b
    rw [e x k,e x k]
    exact h.transverse x k b
  intro t ht g x E u
  have z : pick I t ∈ ids I i := by rw [← ht,(card I t).2.2.2]; exact .inr (.inr rfl)
  obtain ⟨a,b⟩ := h.walls t ht g x E u
  refine ⟨a.congr ?_,b.congr ?_⟩
  all_goals rintro _ (rfl|rfl|rfl) <;> first | exact e _ E _ | exact e _ z _

#print axioms Record.transport

end TriangleTree.Book.Jacket.Repaired
end
