import PolygonBoundary

noncomputable section
namespace SaddlePolygon.Boundary

theorem firstOf {α : Type*} (s : Finset α) (ne : s.Nonempty) (R : α → α → Prop)
    (irrefl : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (total : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R x y ∨ R y x) :
    ∃ x ∈ s, ∀ y ∈ s, x ≠ y → R x y := by
  classical
  let before (x : α) := s.filter fun y => R y x
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image s (fun t => (before t).card) ne
  refine ⟨x,hx,?_⟩
  intro y hy diff
  rcases total x hx y hy diff with h | h
  · exact h
  · have sub : before y ⊂ before x := by
      constructor
      · intro t ht
        obtain ⟨ht,u⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨ht,tr t y x u h⟩
      · intro bad
        exact irrefl y (Finset.mem_filter.mp (bad
          (show y ∈ before x from Finset.mem_filter.mpr ⟨hy,h⟩))).2
    exact False.elim (not_lt_of_ge (least y hy) (Finset.card_lt_card sub))

namespace Outline
variable {K : Set Point} (P : Outline K)

abbrev Vertex := ↥P.verts

theorem inhabited : Nonempty P.Vertex := by
  obtain ⟨x,hx,_⟩ := P.other (0,0)
  exact ⟨⟨x,hx⟩⟩

theorem mem (i : P.Vertex) : i.val ∈ K := by
  have h := subset_convexHull ℝ (P.verts : Set Point) i.property
  rwa [P.hull] at h

def before (i j k : P.Vertex) : Prop := 0 < turn i.val j.val k.val

theorem irr (i j : P.Vertex) : ¬P.before i j j := by simp [before]

theorem tot (i j k : P.Vertex) (ij : j ≠ i) (ik : k ≠ i) (jk : j ≠ k) :
    P.before i j k ∨ P.before i k j := by
  have h := P.general i.property j.property k.property
    (fun h => ij (Subtype.ext h.symm)) (fun h => ik (Subtype.ext h.symm))
    (fun h => jk (Subtype.ext h))
  unfold before
  rw [flip i.val k.val j.val]
  rcases h.lt_or_gt with u|u
  · exact Or.inr (by linarith)
  · exact Or.inl u

theorem tr (i j k l : P.Vertex) :
    P.before i j k → P.before i k l → P.before i j l :=
  P.trans i.property j.property k.property l.property

theorem lastOf (i : P.Vertex) (s : Finset P.Vertex) (ne : s.Nonempty)
    (avoid : i ∉ s) : ∃ b ∈ s, ∀ c ∈ s, b ≠ c → P.before i c b := by
  apply firstOf s ne (fun b c => P.before i c b) (P.irr i)
    (fun x y z u v => P.tr i z y x v u)
  intro x hx y hy h
  exact P.tot i y x (fun eq => avoid (eq ▸ hy)) (fun eq => avoid (eq ▸ hx)) h.symm

structure Edge (i j : P.Vertex) : Prop where
  diff : i ≠ j
  support : ∀ k : P.Vertex, i ≠ k → j ≠ k → 0 < turn i.val j.val k.val

theorem adjacent (i : P.Vertex) : (∃ j, P.Edge i j) ∧ (∃ k, P.Edge k i) := by
  classical
  let s := Finset.univ.erase i
  have ne : s.Nonempty := by
    obtain ⟨x,hx,diff⟩ := P.other i.val
    exact ⟨⟨x,hx⟩,Finset.mem_erase.mpr ⟨fun eq => diff (congrArg Subtype.val eq),
      Finset.mem_univ _⟩⟩
  constructor
  · obtain ⟨j,hj,fst⟩ := firstOf s ne (P.before i) (P.irr i) (P.tr i)
      (fun x hx y hy => P.tot i x y (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1)
    exact ⟨j,(Finset.mem_erase.mp hj).1.symm,fun k ik jk =>
      fst k (Finset.mem_erase.mpr ⟨ik.symm,Finset.mem_univ _⟩) jk⟩
  · obtain ⟨j,hj,lst⟩ := P.lastOf i s ne (Finset.notMem_erase _ _)
    refine ⟨j,(Finset.mem_erase.mp hj).1,?_⟩
    intro k jk ik
    rw [cycle]
    exact lst k (Finset.mem_erase.mpr ⟨ik.symm,Finset.mem_univ _⟩) jk

def next (i : P.Vertex) : P.Vertex := (P.adjacent i).1.choose
def prev (i : P.Vertex) : P.Vertex := (P.adjacent i).2.choose
theorem edge_next (i : P.Vertex) : P.Edge i (P.next i) := (P.adjacent i).1.choose_spec
theorem edge_prev (i : P.Vertex) : P.Edge (P.prev i) i := (P.adjacent i).2.choose_spec

theorem next_unique {i j : P.Vertex} (h : P.Edge i j) : P.next i = j := by
  by_contra bad
  have u := h.support _ (P.edge_next i).diff (Ne.symm bad)
  have v := (P.edge_next i).support _ h.diff bad
  rw [flip] at u
  linarith

theorem prev_unique {i j : P.Vertex} (h : P.Edge j i) : P.prev i = j := by
  by_contra bad
  have u := h.support _ (Ne.symm bad) (P.edge_prev i).diff.symm
  have v := (P.edge_prev i).support _ bad h.diff.symm
  rw [cycle,flip] at u
  rw [cycle] at v
  linarith

@[simp] theorem next_prev (i : P.Vertex) : P.next (P.prev i) = i :=
  P.next_unique (P.edge_prev i)

@[simp] theorem prev_next (i : P.Vertex) : P.prev (P.next i) = i :=
  P.prev_unique (P.edge_next i)

theorem distinct (i : P.Vertex) : P.prev i ≠ P.next i := by
  intro eq
  have f := P.edge_next i
  have g := P.edge_prev i
  rw [eq] at g
  obtain ⟨x,hx,h⟩ := P.off_line (a:=i.val) (b:=(P.next i).val)
    (fun e => f.diff (Subtype.ext e))
  let k : P.Vertex := ⟨x,hx⟩
  change turn i.val (P.next i).val k.val ≠ 0 at h
  have ik : i ≠ k := by intro e; rw [← e,turn1] at h; contradiction
  have jk : P.next i ≠ k := by intro e; rw [← e,turn2] at h; contradiction
  have u := f.support k ik jk
  have v := g.support k jk ik
  rw [cycle,flip] at v
  linarith

#print axioms SaddlePolygon.Boundary.Outline.distinct

end Outline
end SaddlePolygon.Boundary
