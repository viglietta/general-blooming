import IntegerTriangleHorizontal
import GateShape

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] {s : ι → Set α}
    {T : Rooted ι}

def block (s : ι → Set α) (x : α) : Finset ι := Finset.univ.filter (fun i => x ∈ s i)

def nbr (s : ι → Set α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => y ≠ x ∧ ∃ i, hits s x y i)

def group (s : ι → Set α) (x y : α) : Finset ι :=
  Finset.univ.filter (hits s x y)

omit [Fintype α] in
theorem block_mem {x : α} {i : ι} : i ∈ block s x ↔ x ∈ s i := by simp [block]

omit [Fintype α] [Fintype ι] in
theorem parent_labels (P : Patch ι α) {x y : α} (a : ι)
    (h : x ∈ P.corners a) (u : ∀ i, x ∈ P.corners i → P.rank a ≤ P.rank i)
    (i : ι) (w : hits P.corners x y i) :
    y ∈ P.corners a ∨ ∃ t, x ∈ P.corners t ∧ t ≠ a ∧ P.tip t = y := by
  by_cases e : i = a
  · exact .inl (e ▸ w.2)
  by_cases d : P.tip i = y
  · exact .inr ⟨i,w.1,e,d⟩
  have g := P.drops_at e (u i w.1)
  exact parent_labels P a h u (P.parent i)
    ⟨(P.lift e (u i w.1) w.1 h).2.2,P.old i g y w.2 (Ne.symm d)⟩
termination_by P.rank i
decreasing_by exact P.drops i g

theorem nbr_bound (h : Growth.Frame T s) (c : Fintype.card α = Fintype.card ι + 2) (x : α) :
    (nbr s x).card ≤ (block s x).card + 1 := by
  let P := h.patch c.ge
  have u : (block s x).Nonempty := by
    obtain ⟨i,e⟩ := h.uses x
    exact ⟨i,block_mem.mpr e⟩
  obtain ⟨a,ha,t⟩ := Finset.exists_min_image _ P.rank u
  let A := (s a).toFinset.erase x
  let B := ((block s x).erase a).image P.tip
  have w := block_mem.mp ha
  have q : nbr s x ⊆ A ∪ B := by
    intro y m
    obtain ⟨_,d,i,e⟩ := Finset.mem_filter.mp m
    rcases parent_labels P (x:=x) (y:=y) a w (fun i f => t i (block_mem.mpr f)) i e with z|⟨j,b,n,f⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨d,Set.mem_toFinset.mpr z⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_erase.mpr ⟨n,block_mem.mpr b⟩,f⟩)
  have y := ((Finset.card_le_card q).trans (Finset.card_union_le A B)).trans
    (Nat.add_le_add_left (Finset.card_image_le (f:=P.tip) (s:=(block s x).erase a)) _)
  unfold A at y
  rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr w),Set.toFinset_card,(h.three a).size,
    Finset.card_erase_of_mem ha] at y
  have z := Finset.card_pos.mpr u
  omega

#print axioms nbr_bound
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
