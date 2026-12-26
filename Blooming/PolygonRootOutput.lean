import PolygonRootSupport

noncomputable section
namespace SaddlePolygon.Root
open FreeNet Boundary

variable {E V : Type} [Fintype E] [Fintype V]

def poly (E V : Type) [Fintype E] [Fintype V] : Outline (root E V) :=
  (from_list generator (hull E V).symm (full E V)).choose

theorem endpoints (l : Label E V) :
    ∃ j : (poly E V).Vertex, j.val = tip l false ∧ ((poly E V).next j).val = tip l true := by
  apply (poly E V).exposed (tip_root l false) (tip_root l true) (distinct l)
  intro k
  obtain ⟨⟨m,b⟩,h⟩ := (poly E V).mandatory (hull E V) k
  rw [← h]
  by_cases e : l = m
  · subst m
    cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (strict e (tip_mem _ _)))

def first (l : Label E V) := (endpoints l).choose

@[simp] theorem first_val (l : Label E V) : (first l).val = tip l false :=
  (endpoints l).choose_spec.1

@[simp] theorem second_val (l : Label E V) :
    ((poly E V).next (first l)).val = tip l true := (endpoints l).choose_spec.2

def vertices (E V : Type) [Fintype E] [Fintype V] :
    Label E V × Bool ≃ (poly E V).Vertex where
  toFun p := ⟨generator p,by
    rcases p with ⟨l,b⟩
    cases b
    · change tip l false ∈ (poly E V).verts
      rw [← first_val]; exact (first l).property
    · change tip l true ∈ (poly E V).verts
      rw [← second_val]; exact ((poly E V).next (first l)).property⟩
  invFun j := ((poly E V).mandatory (hull E V) j).choose
  left_inv p := injective (Exists.choose_spec ((poly E V).mandatory (hull E V) _))
  right_inv j := Subtype.ext (Exists.choose_spec ((poly E V).mandatory (hull E V) j))

theorem card (E V : Type) [Fintype E] [Fintype V] :
    (poly E V).verts.card = 2 * (Fintype.card (Pin E V) + 1) := by
  simpa [Outline.Vertex,Label,mul_comm] using (Fintype.card_congr (vertices E V)).symm

theorem rational (j : (poly E V).Vertex) : RatPt j.val := by
  obtain ⟨p,h⟩ := (poly E V).mandatory (hull E V) j
  rw [← h]
  exact rational_generator p

abbrev Index (E V : Type) [Fintype E] [Fintype V] :=
  (poly E V).Index (first none)

def label (l : Label E V) : Index E V := ((poly E V).labels (first none)).symm (first l)

@[simp] theorem decode (l : Label E V) :
    (poly E V).labels (first none) (label l) = first l := Equiv.apply_symm_apply _ _

@[simp] theorem bridge (E V : Type) [Fintype E] [Fintype V] :
    label (E:=E) (V:=V) none = 0 := by
  apply ((poly E V).labels (first none)).injective
  rw [decode,Outline.labels_zero]

theorem label_injective : Function.Injective (label (E:=E) (V:=V)) := by
  intro l k h
  have e := congrArg ((poly E V).labels (first none)) h
  rw [decode,decode] at e
  have t : generator (l,false) = generator (k,false) := by
    change tip l false = tip k false
    rw [← first_val,← first_val,e]
  exact congrArg Prod.fst (injective t)

theorem nonadjacent (l k : Label E V) : label l + 1 ≠ label k := by
  intro h
  have e := congrArg ((poly E V).labels (first none)) h
  rw [Outline.labels_next,decode,decode] at e
  have t : generator (l,true) = generator (k,false) := by
    change tip l true = tip k false
    rw [← second_val,← first_val,e]
  exact (by decide : true ≠ false) (congrArg Prod.snd (injective t))

theorem front (l : Label E V) {μ : ℝ} (h : (poly E V).Margin μ)
    (shift : (poly E V).Vertex → ℝ) (u : ℝ) :
    ((poly E V).namedCorners (first none) h shift).edge (label l) u 0 =
      ((point l u).1,(point l u).2,0) := by
  rw [Outline.namedEdge,Outline.labels_next,decode,first_val,second_val,point_mix]
  rfl

theorem edge_iff (l : Label E V) {μ : ℝ} (h : (poly E V).Margin μ)
    (shift : (poly E V).Vertex → ℝ) (x : Point) :
    x ∈ piece l ↔ ∃ u ∈ Set.Icc (0:ℝ) 1,
      ((poly E V).namedCorners (first none) h shift).edge (label l) u 0 =
        (x.1,x.2,0) := by
  rw [piece_iff]
  simp only [front,and_true,Prod.ext_iff]

#print axioms SaddlePolygon.Root.vertices
#print axioms SaddlePolygon.Root.card
#print axioms SaddlePolygon.Root.rational
#print axioms SaddlePolygon.Root.nonadjacent
#print axioms SaddlePolygon.Root.edge_iff

end SaddlePolygon.Root
