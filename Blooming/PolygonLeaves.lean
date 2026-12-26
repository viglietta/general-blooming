import MountWhole

noncomputable section
namespace SaddlePolygon
open SaddleMount FreeNet

def lineL (r i A : ℝ) : Line :=
  ⟨r^10*(A-1),1/r^3+r^10*SaddleKin.intercept i (2*r^20*i) (1/r^3) (r^10)⟩

def lineR (r j B : ℝ) : Line :=
  ⟨r^10*(1-B),1/r^3-r^10*SaddleKin.intercept j (2*r^20*j) (-(1/r^3)) (r^10)⟩

def midpoint (r i : ℝ) := SaddleKin.center (1/r) (1/r^40) i

theorem hinge_left (r i A : ℝ) :
    Pair.segmentL r i A = hinge (midpoint r i) (lineL r i A) := by
  ext p
  simp only [Pair.segmentL,hinge,midpoint,Line.atX,Set.mem_ofPred_eq,Pair.hingeL,
    SaddleKin.leftH,SaddleKin.line,lineL]
  ring_nf

theorem hinge_right (r j B : ℝ) :
    Pair.segmentR r j B = hinge (midpoint r j) (lineR r j B) := by
  ext p
  simp only [Pair.segmentR,hinge,midpoint,Line.atX,Set.mem_ofPred_eq,Pair.hingeR,
    SaddleKin.rightH,SaddleKin.line,lineR]
  ring_nf

variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

theorem nondegenerateL (l : L E) :
    rectangle 1 (d.jmax+1) (d.r^6) ⊆ interior (coreL (d.build G j₀) l) ∧
    ((d.jmax+1)/2,3*d.r^6/4) ∈ interior (coreL (d.build G j₀) l) := by
  rw [coreL_eq]
  exact ⟨(row_valid d G j₀ l).inside,by simpa using (row_valid d G j₀ l).center⟩

theorem nondegenerateR (k : R V) :
    rectangle (-1) (d.imax+1) (d.r^6) ⊆ interior (coreR (d.build G j₀) k) ∧
    ((d.imax+1)/2,-(3*d.r^6/4)) ∈ interior (coreR (d.build G j₀) k) := by
  rw [coreR_eq]
  exact ⟨(col_valid d G j₀ k).inside,by simpa using (col_valid d G j₀ k).center⟩

abbrev Slots (I : Type) := PlateIndex I

theorem slots (I : Type) [Fintype I] : Fintype.card (Slots I) = 2*Fintype.card I + 4 := by
  simp [Slots,PlateIndex,Index,Fintype.card_sum,Fintype.card_prod]
  ring

theorem sparse_plate {I : Type} (h : Index I → Point) (c : ℝ) (g : Line) :
    ∃ f : Slots I → Point, convexHull ℝ (hinge c g ∪ Set.range h) = convexHull ℝ (Set.range f) ∧
      ∀ j, f j ∈ Set.range (ends c g) ∨ f j ∈ Set.range h := by
  let a := ends c g
  obtain ⟨ha,hb⟩ := hinge_generators c g
  refine ⟨Sum.elim a h,?_,?_⟩
  · have u : Set.range (Sum.elim a h) = Set.range a ∪ Set.range h := by
      ext x
      constructor
      · rintro ⟨i|j,rfl⟩
        · exact Or.inl ⟨i,rfl⟩
        · exact Or.inr ⟨j,rfl⟩
      · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
        · exact ⟨.inl i,rfl⟩
        · exact ⟨.inr j,rfl⟩
    rw [u]
    apply Set.Subset.antisymm _ (convexHull_mono (Set.union_subset_union_left _ ha))
    apply convexHull_min _ (convex_convexHull _ _)
    exact Set.union_subset (hb.trans (convexHull_mono Set.subset_union_left))
      (Set.subset_union_right.trans (subset_convexHull ℝ _))
  · rintro (i|j)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨j,rfl⟩

private theorem pad {I : Type} {p : I → Prop} {S : Set Point} {Q : Point → Prop}
    (v : ∃ f : Slots (Subtype p) → Point, S = convexHull ℝ (Set.range f) ∧ ∀ j, Q (f j)) :
    ∃ f : Slots I → Point, S = convexHull ℝ (Set.range f) ∧ ∀ j, Q (f j) := by
  classical
  obtain ⟨f,h,g⟩ := v
  let e : Slots (Subtype p) → Slots I := Sum.map id (Sum.map id (Prod.map Subtype.val id))
  have t : Function.Injective e := by
    rintro (a|a|⟨⟨a,ha⟩,b⟩) (c|c|⟨⟨c,hc⟩,d⟩) <;> simp [e]
  have : Nonempty (Slots (Subtype p)) := ⟨.inl false⟩
  refine ⟨f ∘ Function.invFun e,?_,fun j => g _⟩
  rw [Set.range_comp, (Function.leftInverse_invFun t).surjective.range_eq,Set.image_univ,h]

theorem sparseL (l : L E) :
    ∃ h : Slots (G.rowsAt j₀ l) → Point, plateL d G j₀ l = convexHull ℝ (Set.range h) ∧
      ∀ j, h j ∈ Set.range (ends (midpoint d.r (d.row l)) (lineL d.r (d.row l) (d.A l))) ∨
        h j ∈ seedsL (d.build G j₀) l := by
  unfold plateL
  rw [hinge_left]
  exact sparse_plate _ _ _

theorem polygonL [Fintype V] (l : L E) :
    (interior (plateL d G j₀ l)).Nonempty ∧
    ∃ h : Slots (R V) → Point, plateL d G j₀ l = convexHull ℝ (Set.range h) ∧
      ∀ j, h j ∈ Set.range (ends (midpoint d.r (d.row l)) (lineL d.r (d.row l) (d.A l))) ∨
        h j ∈ seedsL (d.build G j₀) l := by
  exact ⟨(thickL d G j₀ l).mono (interior_mono (convexHull_mono Set.subset_union_right)),
    pad (p := fun k => (G.rect j₀ l k).isSome = true)
      (Q := fun x => x ∈ Set.range (ends (midpoint d.r (d.row l)) (lineL d.r (d.row l) (d.A l))) ∨
          x ∈ seedsL (d.build G j₀) l) (sparseL d G j₀ l)⟩

theorem sparseR (k : R V) :
    ∃ h : Slots (G.colsAt j₀ k) → Point, plateR d G j₀ k = convexHull ℝ (Set.range h) ∧
      ∀ j, h j ∈ Set.range (ends (midpoint d.r (d.col k)) (lineR d.r (d.col k) (d.B k))) ∨
        h j ∈ seedsR (d.build G j₀) k := by
  unfold plateR
  rw [hinge_right]
  exact sparse_plate _ _ _

theorem polygonR [Fintype E] (k : R V) :
    (interior (plateR d G j₀ k)).Nonempty ∧
    ∃ h : Slots (L E) → Point, plateR d G j₀ k = convexHull ℝ (Set.range h) ∧
      ∀ j, h j ∈ Set.range (ends (midpoint d.r (d.col k)) (lineR d.r (d.col k) (d.B k))) ∨
        h j ∈ seedsR (d.build G j₀) k := by
  exact ⟨(thickR d G j₀ k).mono (interior_mono (convexHull_mono Set.subset_union_right)),
    pad (p := fun l => (G.rect j₀ l k).isSome = true)
      (Q := fun x => x ∈ Set.range (ends (midpoint d.r (d.col k)) (lineR d.r (d.col k) (d.B k))) ∨
          x ∈ seedsR (d.build G j₀) k) (sparseR d G j₀ k)⟩

#print axioms SaddlePolygon.polygonL
#print axioms SaddlePolygon.polygonR
#print axioms SaddlePolygon.slots

end SaddlePolygon
