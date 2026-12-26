import DividerSeeds

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open scoped Classical

variable {J : Type} {r : ℝ} (D : Strip r J)

open SaddlePolygon.Boundary

theorem small_shift {j : J} (a : j ∈ D.active) : |D.shift j| ≤ r^44 := by
  rcases D.offset j a with h|⟨w,pos,le,h⟩
  · rw [h,ordinaryOffset,abs_le]
    constructor <;> linarith [pow_pos D.small.pos 44]
  rw [h,abs_le]
  constructor <;> linarith

theorem in_range {j : J} {x} (a : D.l j ≤ x) (b : x ≤ D.b j) :
    |x-D.site j| ≤ 5*r^24 := by
  unfold l GuardChord.left at a
  unfold Strip.b GuardChord.right at b
  have d := pow_pos D.small.pos 24
  apply abs_le.mpr
  constructor
  · linarith only [a,d,mul_le_mul_of_nonneg_left (abs_le.mp (D.bands j).1).1 d.le]
  · linarith only [b,d,mul_le_mul_of_nonneg_left (D.bands j).2 d.le]

theorem sample_height {j : J} {x} (a : D.l j ≤ x) (b : x ≤ D.b j) (hj : j ∈ D.active) :
    |(D.chordAt j).atX x| ≤ 3*r^18 := by
  have b₁ : |D.h j| ≤ 2*r^18 := saddle_bound D.small D.row (D.site_abs j)
  have b₂ : |D.slopeAt j| ≤ 2*r^19 := tangent_bound D.small (D.site_abs j)
  have ab := Pair.abs_prod b₂ (D.in_range a b)
  rw [show 2*r^19*(5*r^24) = 10*r^43 by ring] at ab
  rw [chordAt,chord_at,abs_le]
  constructor <;> linarith only [abs_le.mp b₁,abs_le.mp ab,
    abs_le.mp (D.small_shift hj),D.small.drop 43 18,D.small.drop 44 18,pow_pos D.small.pos 18]

theorem forward {j : J} {x} (a : D.l j ≤ x) (b : x ≤ D.b j) (hj : j ∈ D.active) :
    (D.dot j x).2 < (attachment r D.s D.I D.A x).2 := by
  have pr := D.small.pos
  have k := pow_pos pr 10
  have p : |D.s| ≤ 1 := by nlinarith [D.sign,sq_abs D.s,abs_nonneg D.s]
  have dx := D.in_range a b
  have xi : |x| ≤ 2/r := by
    have t : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [D.small.tiny])
    rw [show (2:ℝ)/r = 2*(1/r) by ring,abs_le]
    constructor <;> linarith only [abs_le.mp (D.site_abs j),abs_le.mp dx,t,D.small.drop 24 0]
  have az := Pair.abs_prod D.slope xi
  rw [show 2*r^39*(2/r) = 4*r^38 by
    field_simp
    ring] at az
  have tr : |SaddleKin.line D.I D.A x - x| ≤ 5/r := by
    have t : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [D.small.tiny])
    rw [show (5:ℝ)/r = 2/r+2/r+1/r by ring,SaddleKin.line,abs_le]
    constructor <;> linarith only [abs_le.mp xi,abs_le.mp D.intercept,abs_le.mp az,
      t,D.small.drop 38 0]
  have tt := Pair.abs_prod (Pair.abs_prod p (abs_of_pos k).le) tr
  rw [show 1*r^10*(5/r) = 5*r^9 by field_simp] at tt
  have hz := Pair.abs_prod p (D.sample_height a b hj)
  have big : 1 ≤ 1/r^3 := (le_div_iff₀ (pow_pos pr 3)).mpr (by linarith [D.small.drop 3 0])
  unfold dot Line.graph attachment
  dsimp only
  linarith only [abs_le.mp hz,abs_le.mp tt,big,D.small.drop 9 0,D.small.drop 18 0]

theorem joint_ne : D.joint (1/2) ≠ D.joint (-(1/2)) := by
  intro h
  have e := congrArg Prod.fst h
  simp only [joint,attachment] at e
  linarith

theorem exposed {P : Point} (hp : D.admissible P) :
    P = D.joint (1/2) ∨ P = D.joint (-(1/2)) ∨
      0 < turn (D.joint (1/2)) (D.joint (-(1/2))) P := by
  rcases hp with e|e|⟨j,hj,x,a,b,rfl⟩
  · exact .inl e
  · exact .inr (.inl e)
  right; right
  have h := D.forward a b hj
  rw [show turn (D.joint (1/2)) (D.joint (-(1/2))) (D.dot j x) =
      (attachment r D.s D.I D.A x).2 - (D.dot j x).2 by
        simp only [turn,joint,attachment,SaddleKin.line,dot,Line.graph]; ring]
  exact sub_pos.mpr h

structure Polygon extends D.Cut where
  poly : Outline (convexHull ℝ (G : Set Point))
  subset : poly.verts ⊆ G
  edge : poly.Vertex
  left : edge.val = D.joint (1/2)
  right : (poly.next edge).val = D.joint (-(1/2))

theorem polygon : Nonempty D.Polygon := by
  obtain ⟨K⟩ := D.make
  obtain ⟨P,hp⟩ := SaddlePolygon.Boundary.extract (g:=K.G) rfl K.full
  obtain ⟨i,a,b⟩ := P.exposed (subset_convexHull ℝ _ K.front) (subset_convexHull ℝ _ K.back)
    D.joint_ne (fun t => D.exposed (K.original _ (hp t.property)))
  exact ⟨⟨K,P,hp,i,a,b⟩⟩

theorem Polygon.sides {D : Strip r J} (K : D.Polygon) :
    3 ≤ K.poly.verts.card ∧ K.poly.verts.card ≤ cost D.active.card := by
  refine ⟨?_,(Finset.card_le_card K.subset).trans K.count⟩
  let P := K.poly
  let i := K.edge
  have a : i.val ≠ (P.next i).val := fun e => (P.edge_next i).diff (Subtype.ext e)
  have b : (P.prev i).val ≠ i.val := fun e => (P.edge_prev i).diff (Subtype.ext e)
  have c : (P.prev i).val ≠ (P.next i).val := fun e => P.distinct i (Subtype.ext e)
  have sub : {(P.prev i).val,i.val,(P.next i).val} ⊆ P.verts := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (P.prev i).property
    · exact i.property
    · exact (P.next i).property
  have h := Finset.card_le_card sub
  simpa [Finset.card_insert_of_notMem,a,b,c] using h

#print axioms polygon
#print axioms Polygon.sides
end FreeNet.Distributed.Twelve.Strip
