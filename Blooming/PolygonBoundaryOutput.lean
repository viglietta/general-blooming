import PolygonBoundaryPanel
import PolygonOutput

noncomputable section
namespace SaddlePolygon.Boundary

variable {K : Set Point}

theorem from_list {I : Type} [Fintype I] (g : I → Point)
    (eq : K = convexHull ℝ (Set.range g)) (full : (interior K).Nonempty) :
    ∃ P : Outline K, P.verts.card ≤ Fintype.card I ∧ (P.verts : Set Point) ⊆ Set.range g := by
  classical
  let s := Finset.univ.image g
  have hs : (s : Set Point) = Set.range g := by simp [s]
  obtain ⟨P,hP⟩ := extract (g:=s) (K:=K) (by rw [hs,← eq]) full
  refine ⟨P,(Finset.card_le_card hP).trans ?_,?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ])
  · rw [← hs]
    exact hP

theorem rational {I : Type} [Fintype I] (g : I → Point)
    (eq : K = convexHull ℝ (Set.range g)) (full : (interior K).Nonempty)
    (q : ∀ i, RatPt (g i)) :
    ∃ P : Outline K, P.verts.card ≤ Fintype.card I ∧ ∀ i : P.Vertex, RatPt i.val := by
  obtain ⟨P,h,sub⟩ := from_list g eq full
  refine ⟨P,h,fun i => ?_⟩
  obtain ⟨j,hj⟩ := sub i.property
  exact hj ▸ q j

namespace Outline
variable (P : Outline K)

theorem mandatory {S : Set Point} (eq : convexHull ℝ S = K) (i : P.Vertex) : i.val ∈ S := by
  by_contra missing
  let a := (P.prev i).val
  let b := i.val
  let c := (P.next i).val
  let T := {z : Point | 0 < turn a b z + turn b c z}
  have sub : S ⊆ T := by
    intro z hz
    have h : z ∈ K := by rw [← eq]; exact subset_convexHull ℝ S hz
    have u := P.support h (P.prev i)
    rw [P.next_prev] at u
    have v := P.support h i
    change 0 ≤ turn a b z at u
    change 0 ≤ turn b c z at v
    have pos : 0 < turn a b c := (P.edge_prev i).support _ (P.distinct i) (P.edge_next i).diff
    change 0 < turn a b z + turn b c z
    by_contra! bad
    have zero : turn a b z = 0 := by linarith
    have zero' : turn b c z = 0 := by linarith
    have e : z = b := by
      apply Prod.ext
      · apply mul_right_cancel₀ pos.ne'
        unfold turn at zero zero' ⊢
        linear_combination (c.1-b.1)*zero - (b.1-a.1)*zero'
      · apply mul_right_cancel₀ pos.ne'
        unfold turn at zero zero' ⊢
        linear_combination (c.2-b.2)*zero - (b.2-a.2)*zero'
    exact missing (show b ∈ S from e ▸ hz)
  have cv : Convex ℝ T := by
    intro x hx y hy s t hs ht h
    change 0 < turn a b x + turn b c x at hx
    change 0 < turn a b y + turn b c y at hy
    change 0 < turn a b (s • x + t • y) + turn b c (s • x + t • y)
    rw [turn_mix h,turn_mix h]
    rcases hs.eq_or_lt with e|e
    · have et : t = 1 := by linarith
      rw [← e,et]; linarith
    · linarith only [mul_pos e hx,mul_nonneg ht hy.le]
  have bad : b ∈ T := convexHull_min sub cv (by rw [eq]; exact P.mem i)
  change 0 < turn a b b + turn b c b at bad
  simp at bad

theorem recover {a b : Point} (ha : a ∈ K) (hab : a ≠ b)
    (f : Point → ℝ) (fa : f a = 0) (fb : f b = 0)
    (lin : ∀ x y : Point, ∀ s t : ℝ, s+t=1 →
      f (s • x + t • y) = s*f x+t*f y)
    (support : ∀ i : P.Vertex, i.val = a ∨ i.val = b ∨ 0 < f i.val) : a ∈ P.verts := by
  by_contra missing
  let T := {z | z = b ∨ 0 < f z}
  have sub : (P.verts : Set Point) ⊆ T := by
    intro p hp
    exact (support ⟨p,hp⟩).resolve_left (fun h => missing (h ▸ hp))
  have cv : Convex ℝ T := by
    intro x hx y hy s t hs ht h
    rcases hs.eq_or_lt with e|e
    · have et : t = 1 := by linarith
      simpa [← e,et] using hy
    rcases ht.eq_or_lt with d|d
    · have es : s = 1 := by linarith
      simpa [← d,es] using hx
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact Or.inl (by rw [← add_smul,h,one_smul])
    · exact Or.inr (by rw [lin _ _ _ _ h,fb,mul_zero,zero_add]; exact mul_pos d hy)
    · exact Or.inr (by rw [lin _ _ _ _ h,fb,mul_zero,add_zero]; exact mul_pos e hx)
    · exact Or.inr (by rw [lin _ _ _ _ h]; exact add_pos (mul_pos e hx) (mul_pos d hy))
  have bad := convexHull_min sub cv (by rwa [P.hull] : a ∈ convexHull ℝ (P.verts : Set Point))
  exact (lt_irrefl (0:ℝ)) (fa ▸ (bad.resolve_left hab))

theorem exposed {a b : Point} (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b)
    (support : ∀ i : P.Vertex, i.val = a ∨ i.val = b ∨ 0 < turn a b i.val) :
    ∃ i : P.Vertex, i.val = a ∧ (P.next i).val = b := by
  have h := P.recover ha ab (turn a b) (turn1 _ _) (turn2 _ _)
    (fun _ _ _ _ e => turn_mix e _ _ _ _) support
  have g := P.recover hb ab.symm (turn a b) (turn2 _ _) (turn1 _ _)
    (fun _ _ _ _ e => turn_mix e _ _ _ _)
    (fun i => by rw [or_left_comm]; exact support i)
  let i : P.Vertex := ⟨a,h⟩
  let j : P.Vertex := ⟨b,g⟩
  have edge : P.Edge i j := by
    refine ⟨fun e => ab (congrArg Subtype.val e),fun k ik jk => ?_⟩
    exact ((support k).resolve_left (fun e => ik (Subtype.ext e.symm))).resolve_left
      (fun e => jk (Subtype.ext e.symm))
  exact ⟨i,rfl,congrArg Subtype.val (P.next_unique edge)⟩

end Outline

open FreeNet SaddleMount

variable {E V : Type} [Fintype E] [Fintype V]

def budget : Pin E V → ℕ
  | .inl _ => 2 * Fintype.card (R V) + 4
  | .inr _ => 2 * Fintype.card (L E) + 4

theorem leaf (G : Network E V) (j₀ : V) (i : Pin E V) :
    ∃ P : Outline (onLeaf G j₀ i), P.verts.card ≤ budget i ∧
      ∀ j : P.Vertex, RatPt j.val ∧ RatVec (original i j.val.1 j.val.2) ∧
        ∀ a : E → Bool, RatVec (moved ((rig E V).angles (G.start a)) i j.val.1 j.val.2) := by
  obtain ⟨full,g,eq,hg⟩ := leaf_output G j₀ i
  have inst : Fintype (LeafSlots i) := by
    cases i <;> simp only [LeafSlots] <;> infer_instance
  have size : Fintype.card (LeafSlots i) = budget i := by
    cases i <;> simp only [LeafSlots,budget] <;> convert slots _ using 1 <;>
      exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  obtain ⟨P,card,sub⟩ := from_list g eq full
  refine ⟨P,card.trans size.le,fun j => ?_⟩
  obtain ⟨t,ht⟩ := sub j.property
  rw [← ht]
  exact hg t

#print axioms SaddlePolygon.Boundary.rational
#print axioms SaddlePolygon.Boundary.Outline.mandatory
#print axioms SaddlePolygon.Boundary.Outline.exposed
#print axioms SaddlePolygon.Boundary.leaf

end SaddlePolygon.Boundary
