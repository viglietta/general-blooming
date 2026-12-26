import IntegerTriangleSeams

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

open Clear.Order.Layout (indices spine valid)
open SaddleKin (Side)
open Fill (index index_value)

def mark {d : Side} {n : ℕ} : Tile d n → Corner
  | .cap .. => .hi
  | _ => .lo

def slot : Piece I → Corner
  | .inl _ => .hi
  | .inr (.inl t) => mark t
  | .inr (.inr t) => mark t

def pick (i : Piece I) : Identifier I := pieceIDs I i (slot I i)

def localStep : Piece I → Prop
  | .inl _ => True
  | .inr (.inl t) => t ≠ spine .left _
  | .inr (.inr t) => t ≠ spine .right _

theorem mark_value {d : Side} {n : ℕ} (h : 0 < n) (i : Tile d n) :
    (Node.array h i (mark i)).val = Page.peak i := by
  obtain ⟨a,b,c⟩ := valid h i
  have t : Page.peak i ≤ 2*n+3 := by
    cases i <;> simp only [indices,Page.peak] at a b c ⊢ <;> omega
  cases i <;> exact index_value t

theorem is_corner {d : Side} {n : ℕ} (h : 0 < n) (i : Tile d n) (v : Corner) :
    (Node.array h i v).val ∈ Page.vertices i := by
  obtain ⟨a,b,c⟩ := valid h i
  cases v
  · exact .inl (index_value (by omega : (indices i).a ≤ 2*n+3))
  · exact .inr (.inl (index_value (by omega : (indices i).b ≤ 2*n+3)))
  exact .inr (.inr (index_value (by omega : (indices i).c ≤ 2*n+3)))

theorem page_intro {d : Side} {n : ℕ} {α : Type} (h : 0 < n) {f : Fin (2*n+4) → α}
    (e : Function.Injective f) {i j : Tile d n} (s : (Page.ordered d h).step i j) :
    f (Node.array h i (mark i)) ∉ range (f ∘ Node.array h j) := by
  rintro ⟨x,z⟩
  have a : Page.rank j < Page.rank i := (Page.ordered d h).lower s
  apply Page.new_corner h i s.1 j (fun y => a.ne (congrArg Page.rank y)) a.le
  rw [← mark_value h i,← e z]
  exact is_corner h j x

theorem ray_intro {n : ℕ} {α : Type} {f : Fin (n+3) → α} (e : Function.Injective f)
    {i j : Fin (n+1)} (s : (Rooted.line n).step i j) :
    f (Node.ray i .hi) ∉ range (f ∘ Node.ray j) := by
  rintro ⟨x,z⟩
  have a : j.val < i.val := (Rooted.line n).lower s
  have l := congrArg Fin.val (e z)
  cases x <;> simp only [Node.ray_zero,Node.ray_one,Node.ray_two,Fin.val_zero] at l <;> omega

theorem row_start (i : A I) :
    pick I (.inl (.inl ⟨i,0⟩)) ∉ words I (.inr (.inl (.bar (orderL I i)))) := by
  rintro ⟨x,h⟩
  change leftID I _ = rowID I i (Node.ray (0 : Fin (rowTurns i + 1)) .hi) at h
  simp [rowID,Node.ray_two,leftID] at h

theorem col_start (i : B I) :
    pick I (.inl (.inr ⟨i,0⟩)) ∉ words I (.inr (.inr (.bar (orderR I i)))) := by
  rintro ⟨x,h⟩
  change rightID I _ = colID I i (Node.ray (0 : Fin (colTurns i + 1)) .hi) at h
  simp [colID,Node.ray_two,rightID] at h
  split_ifs at h <;> cases h

theorem diagram (i j : Board I) (h : (front I).step i j) :
    localStep I (parts I i) → pick I (parts I i) ∉ words I (parts I j) := by
  revert i j
  apply Rooted.on_join
  · apply Rooted.on_mount
    · exact fun _ _ s _ => page_intro (left_size I) (leftID_inj I) s
    · exact fun i _ _ s _ => ray_intro (rowID_inj I i) s
    exact fun i _ => row_start I i
  · apply Rooted.on_mount
    · exact fun _ _ s _ => page_intro (right_size I) (rightID_inj I) s
    · exact fun i _ _ s _ => ray_intro (colID_inj I i) s
    exact fun i _ => col_start I i
  exact fun t => (t rfl).elim

theorem fresh (t : Piece I) (h : localStep I t) :
    let P := half I
    let i := tag I t
    i ≠ P.root ∧ pick I t = P.tip i ∧ pick I t ∉ P.corners (P.parent i) := by
  intro P i
  obtain ⟨b,rfl⟩ := (parts I).surjective t
  have g : b ≠ (front I).root := by intro a; subst b; exact h rfl
  let j := (front I).parent b
  have s : (front I).step b j := ⟨g,rfl⟩
  have e : P.step i (Cover.labels I j) := ((front I).renamed (Cover.labels I) b j).mpr s
  have w : pick I (parts I b) ∉ P.corners (P.parent i) := by
    rw [e.2]
    change _ ∉ ids I _
    rw [on_label]
    exact diagram I b j s h
  refine ⟨e.1,?_,w⟩
  have o : pick I (parts I b) ∈ P.corners i := by
    change _ ∈ ids I (Cover.labels I b)
    rw [on_label]
    exact ⟨slot I _,rfl⟩
  exact by_contradiction fun t => w (P.old i e.1 _ o t)

#print axioms diagram
#print axioms fresh

end TriangleTree.Book.Jacket.Repaired
end
