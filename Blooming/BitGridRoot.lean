import BitGridMotion
import PolygonRootOutput
import PolygonBoundaryGrid

namespace FreeNet.BitGrid
open SaddlePolygon SaddlePolygon.Boundary
variable {E F : Type} [Fintype E] [Fintype F]

theorem root_tip (l : Root.Label E F) (u : ℝ) (hu : Height 0 u) :
    PointBound (ptCost (cost E F)) (Root.point l u) := by
  have r : Height (cost E F) (rho E F) := scalar
  cases l with
  | none =>
    have n : Height 9 9 := Height.numeral 9
    have m : Height 8 8 := Height.numeral 8
    have k : Height 10 10 := Height.numeral 10
    simp only [Root.point,PointBound,Root.T,ptCost,lineCost]
    constructor <;> heightCalc
  | some i =>
    have c : Height (lineCost (cost E F)) (Root.center i) := mid_height r (index i)
    have a : Height (cost E F) (((side i).mount (sc E F)).I (ix i)) := (data i).1
    have b : Height (cost E F) (((side i).mount (sc E F)).A (ix i)) := (data i).2
    have t := hu.sub (Height.one.div Height.two)
    have x := c.add t
    have y := c.sub t
    have f := a.add (b.mul x)
    have g := a.add (b.mul y)
    have h : lineCost (cost E F) + (0+(0+1)+1)+1 ≤ ptCost (cost E F) := by
      unfold ptCost lineCost
      omega
    have k : cost E F + (cost E F + (lineCost (cost E F) + (0+(0+1)+1)+1))+1 ≤
        ptCost (cost E F) := by unfold ptCost lineCost; omega
    cases e : side i
    · simp only [Root.point,e]
      exact ⟨f.mono k,x.mono h⟩
    · simp only [Root.point,e]
      exact ⟨y.mono h,g.mono k⟩

theorem root_height (P : Outline (root E F)) (j : P.Vertex) :
    PointBound (ptCost (cost E F)) j.val := by
  obtain ⟨⟨l,b⟩,h⟩ := P.mandatory (Root.hull E F) j
  rw [←h]
  exact root_tip _ _ (by split; exact Height.one; exact Height.zero)

theorem outline_height (G : Network E F) (j₀ : F) (i : Pin E F)
    (P : Outline (onLeaf G j₀ i)) (j : P.Vertex) :
    PointBound (ptCost (cost E F)) j.val := by
  obtain ⟨g,eq,h⟩ := leaf_height G j₀ i
  obtain ⟨k,hk⟩ := P.mandatory eq.symm j
  rw [←hk]
  exact h k

theorem card_bound {K : Set Point} {I : Type} [Fintype I] (P : Outline K)
    (g : I → Point) (eq : K = convexHull ℝ (Set.range g)) :
    Fintype.card P.Vertex ≤ Fintype.card I := by
  choose f hf using fun j => P.mandatory eq.symm j
  exact Fintype.card_le_of_injective f (fun i j h => Subtype.ext
    ((hf i).symm.trans ((congrArg g h).trans (hf j))))

theorem outline_size (G : Network E F) (j₀ : F) (i : Pin E F)
    (P : Outline (onLeaf G j₀ i)) : Fintype.card P.Vertex ≤ 6*count E F+4 := by
  obtain ⟨g,eq,_⟩ := leaf_height G j₀ i
  rcases i with l|k
  · have h := card_bound P (g : Slots (R F) → Point) eq
    rw [slots] at h
    unfold count
    omega
  · have h := card_bound P (g : Slots (L E) → Point) eq
    rw [slots] at h
    unfold count
    omega

end FreeNet.BitGrid
