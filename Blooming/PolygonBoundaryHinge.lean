import PolygonBoundaryOutput

noncomputable section
namespace SaddlePolygon.Boundary

theorem hinge_hull (c : ℝ) (g : Line) (core : Set Point) :
    convexHull ℝ (Set.range (ends c g) ∪ core) = convexHull ℝ (hinge c g ∪ core) := by
  obtain ⟨ha,hb⟩ := hinge_generators c g
  apply Set.Subset.antisymm (convexHull_mono (Set.union_subset_union_left _ ha))
  apply convexHull_min _ (convex_convexHull _ _)
  exact Set.union_subset (hb.trans (convexHull_mono Set.subset_union_left))
    (Set.subset_union_right.trans (subset_convexHull ℝ _))

theorem hinge_edge {K : Set Point} (P : Outline K) (c : ℝ) (g : Line) (core : Set Point)
    (eq : convexHull ℝ (hinge c g ∪ core) = K)
    (strict : ∀ x ∈ core, x.2 < g.atX x.1) :
    ∃ i : P.Vertex, i.val = ends c g true ∧ (P.next i).val = ends c g false := by
  have h := (hinge_hull c g core).trans eq
  have inc (d : Bool) : ends c g d ∈ K := by
    rw [← h]
    exact subset_convexHull ℝ _ (Or.inl (Set.mem_range_self d))
  apply P.exposed (inc true) (inc false)
  · intro bad
    have he := congrArg Prod.fst bad
    simp only [ends,Line.graph,ite_true,Bool.false_eq_true,ite_false] at he
    linarith
  · intro i
    rcases P.mandatory h i with ⟨b,hb⟩|hc
    · cases b
      · exact Or.inr (Or.inl hb.symm)
      · exact Or.inl hb.symm
    · right; right
      have t := strict i.val hc
      simp only [turn,ends,Line.graph,ite_true,Bool.false_eq_true,ite_false,Line.atX] at t ⊢
      linarith

open FreeNet SaddleMount

theorem height {r : ℝ} (s : Pair.Small r) : r^6 < 1/r^3 - 2*r^9 := by
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (pow_pos s.pos 3)]
  linarith only [s.drop 9 0,s.drop 12 0]

theorem aboveL {r i A x : ℝ} (s : Pair.Small r) (hi : 1 ≤ i) (hi' : i ≤ 1/r)
    (ha : 0 ≤ A) (hx : 0 ≤ x) (hx' : x ≤ 1/r) : r^6 < (lineL r i A).atX x := by
  have hr := s.pos
  have h := (SaddleKin.intercept_bound (SaddleKin.Bridge.scale s) (m:=1/r^3)
    hi hi' (by rw [abs_of_pos (by positivity : 0 < (1:ℝ)/r^3)])).1
  change 0 < SaddleKin.intercept i (2*r^20*i) (1/r^3) (r^10) at h
  have ht := mul_le_mul_of_nonneg_left hx' (pow_pos hr 10).le
  rw [show r^10*(1/r)=r^9 by field_simp] at ht
  simp only [lineL,Line.atX]
  linarith only [height s,ht,mul_nonneg (pow_pos hr 10).le (mul_nonneg ha hx),
    mul_pos (pow_pos hr 10) h,pow_pos hr 9]

theorem aboveR {r j B x : ℝ} (s : Pair.Small r) (hj : 1 ≤ j) (hj' : j ≤ 1/r)
    (hb : B ≤ 2*r^39) (hx : 0 ≤ x) : r^6 < (lineR r j B).atX x := by
  have hr := s.pos
  have h := (SaddleKin.intercept_bound (SaddleKin.Bridge.scale s) (m:=-(1/r^3))
    hj hj' (by rw [abs_neg,abs_of_pos (by positivity : 0 < (1:ℝ)/r^3)])).2
  change SaddleKin.intercept j (2*r^20*j) (-(1/r^3)) (r^10) ≤ 2*j at h
  have ht := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hj'
    (by norm_num : (0:ℝ) ≤ 2))) (pow_pos hr 10).le
  rw [show r^10*(2*(1/r))=2*r^9 by field_simp] at ht
  have hb' : 0 ≤ 1-B := by linarith only [hb,s.drop 39 0]
  simp only [lineR,Line.atX]
  linarith only [height s,ht,mul_nonneg (mul_nonneg (pow_pos hr 10).le hb') hx]

theorem height_right {p : Pair} {r x y : ℝ} (D : p.Design r)
    (hx : |x| ≤ 1/r) (hy : y ≤ p.upper x) : y ≤ r^6 := by
  have h := D.pos
  have more : (1:ℝ)/r ≤ 7/r := by gcongr; norm_num
  unfold Pair.upper at hy
  linarith only [hy,abs_le.mp D.h,abs_le.mp (D.tangent D.k D.i (hx.trans more)),
    D.penalty p.A (x-p.i),D.drop 18 6,D.drop 44 6,pow_pos h 6]

variable {E V : Type} (d : Layout E V) (G : Network E V) (j₀ : V)

theorem left_edge (l : L E) (P : Outline (plateL d G j₀ l)) :
    let a := ends (midpoint d.r (d.row l)) (lineL d.r (d.row l) (d.A l))
    ∃ i : P.Vertex, i.val = a true ∧ (P.next i).val = a false := by
  apply hinge_edge P _ _ (seedsL (d.build G j₀) l) (by rw [← hinge_left]; rfl)
  intro x hx
  obtain ⟨lo,hi,hz,_⟩ := seeds_subsetL d G j₀ l hx
  exact lt_of_le_of_lt hz (aboveL (r:=d.r) d.small (d.rows l).1 (by linarith [d.im,(d.rows l).2])
    (d.ha l).1 lo (hi.trans d.jm))

theorem right_edge (k : R V) (P : Outline (plateR d G j₀ k)) :
    let a := ends (midpoint d.r (d.col k)) (lineR d.r (d.col k) (d.B k))
    ∃ i : P.Vertex, i.val = a true ∧ (P.next i).val = a false := by
  apply hinge_edge P _ _ (seedsR (d.build G j₀) k) (by rw [← hinge_right]; rfl)
  intro x hx
  obtain ⟨lo,hi,_,hz⟩ := seeds_subsetR d G j₀ k hx
  have D := (d.valid G j₀).design .s k
  have hu := height_right D (by rw [abs_of_nonneg lo]; exact hi.trans d.im) (hz .s)
  exact lt_of_le_of_lt hu (aboveR (r:=d.r) d.small (d.cols k).1 (by linarith [d.jm,(d.cols k).2])
    (d.hb k).2 lo)

#print axioms SaddlePolygon.Boundary.left_edge
#print axioms SaddlePolygon.Boundary.right_edge

end SaddlePolygon.Boundary
