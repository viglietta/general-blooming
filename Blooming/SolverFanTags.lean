import SolverBookOutputTags
import SolverFanUnique
import SolverFanJointMeasure

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 375000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {z : |δ| ≤ 3} {F : CutBook I} {v : Blade I → ℝ} {i j : Tag I}

theorem named (i : Tag I) : ∃ x, i = tag I x :=
  ⟨piece I i,((numbering I).left_inv i).symm⟩

def pieceKey (I : SingleCut.Instance k) : Piece I → Key I
  | .inl (.inl i) => .inl (some i.1)
  | .inl (.inr j) => .inr (some j.1)
  | .inr (.inl _) => .inl none
  | .inr (.inr _) => .inr none

namespace CutBook

private theorem placed_ok (P : SaddleShell.Placement) (f : Face) (pos : 0 < Spine.size f) :
    0 < Spine.size (transport P f) := by
  rw [(TriangleTree.Blade.Joint.same_lengths (P := P) (b := f) rfl).size_eq]
  exact pos

private theorem chart_ok {m : ℕ} (C : FanSample.Chart m) (i : Fin (m+1)) :
    0 < Spine.size (C.chain.face i) := C.chain.proper i

private theorem chart_named {m : ℕ} (C : FanSample.Chart m) (i : Fin (m+1))
    (g : Face) (e : g = C.chain.face i) : 0 < Spine.size g := by
  rw [e]
  exact chart_ok C i

private theorem named_pos (g f : Face) (e : g = f) (p : 0 < Spine.size f) :
    0 < Spine.size g := by rwa [e]

private theorem by_parts (P : Tag I → Prop)
    (a : ∀ p : RowFan I, P (tag I (.inl (.inl p))))
    (b : ∀ q : ColFan I, P (tag I (.inl (.inr q))))
    (c : ∀ x, P (tag I (.inr (.inl x))))
    (d : ∀ y, P (tag I (.inr (.inr y)))) (i : Tag I) : P i := by
  obtain ⟨(p|q)|(x|y),rfl⟩ := named i
  · exact a p
  · exact b q
  · exact c x
  exact d y

private theorem by_material (W : Tag I → Face)
    (r : ∀ i : A I, FanSample.Chart (rowTurns i)) (c : ∀ j : B I, FanSample.Chart (colTurns j))
    (h : ∀ p : RowFan I, W (tag I (.inl (.inl p))) = (r p.1).chain.face p.2)
    (k : ∀ q : ColFan I, W (tag I (.inl (.inr q))) = (c q.1).chain.face q.2)
    (s : ∀ x, W (tag I (.inr (.inl x))) = face F.left x)
    (t : ∀ y, W (tag I (.inr (.inr y))) = face F.right y)
    (a : ∀ x : Tile .left (Fintype.card (A I)), 0 < Spine.size (face F.left x))
    (b : ∀ x : Tile .right (Fintype.card (B I)), 0 < Spine.size (face F.right x))
    (i : Tag I) : 0 < Spine.size (W i) := by
  refine by_parts (I:=I) (fun x => 0 < Spine.size (W x)) ?_ ?_ ?_ ?_ i
  · exact fun p => chart_named (r p.1) p.2 _ (h p)
  · exact fun q => chart_named (c q.1) q.2 _ (k q)
  · exact fun x => named_pos _ _ (s x) (a x)
  exact fun y => named_pos _ _ (t y) (b y)

theorem proper_of_tiles
    (a : ∀ x : Tile .left (Fintype.card (A I)), 0 < Spine.size (face F.left x))
    (b : ∀ x : Tile .right (Fintype.card (B I)), 0 < Spine.size (face F.right x))
    (i : Tag I) : 0 < Spine.size (F.placed S T z v θ i) := by
  refine placed_ok (ambient S T v θ (slot I i)) (F.material S T z i) ?_
  exact by_material (F:=F) (F.material S T z)
    (fun i => rowTrim S T z i (F.rows i)) (fun j => colTrim S T z j (F.cols j))
    (fun p => (F.rowTag S T z p).1) (fun q => (F.colTag S T z q).1)
    (fun x => (F.leftName S T z x).1) (fun y => (F.rightName S T z y).1) a b i

private theorem undo {P : SaddleShell.Placement} {f g : Face}
    (m : vertices (transport P f) ⊆ vertices (transport P g)) :
    vertices f ⊆ vertices g := by
  intro x hx
  have v : P.f x ∈ vertices (transport P f) := by
    rcases hx with rfl|rfl|h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr (congrArg P.f (show x = f.hi from h)))
  rcases m v with a|b|c
  · exact .inl (P.injective a)
  · exact .inr (.inl (P.injective b))
  exact .inr (.inr (P.injective c))

theorem material_subset (eq : slot I i = slot I j)
    (m : vertices (F.placed S T z v θ i) ⊆ vertices (F.placed S T z v θ j)) :
    vertices (F.material S T z i) ⊆ vertices (F.material S T z j) := by
  rw [placed,placed,eq] at m
  exact undo m

#print axioms proper_of_tiles
#print axioms material_subset
end CutBook
end TriangleTree.Book.Output
