import SolverWingCut
import SolverWingStations
import SolverWingVertex

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress
open Balance
open scoped Classical
noncomputable section
variable {k : ℕ} {I : SingleCut.Instance k} {n m : ℕ}

def zig {X : Type} [DecidableEq X] (e : X ≃ Fin n) (H : Stations X)
    (gap : ∀ i j, e i < e j → H.atX i + 1 ≤ H.atX j) :=
  Zigzag.build e H gap

def wallTest (G : Design I) (e : A I ≃ Fin n) (f : B I ≃ Fin m)
    (x : A I → ℝ) (y : B I → ℝ)
    (a : ∀ i j, e i < e j → x i + 1 ≤ x j)
    (b : ∀ i j, f i < f j → y i + 1 ≤ y j) :=
  let P := zig e (Balance.left G x) a
  let Q := zig f (Balance.right G y) b
  ∀ (α : Zigzag.Cut n → ℝ) (β : Zigzag.Cut m → ℝ) (z : ℝ), 0 ≤ z →
    Book.Machine.wall α β z → ∃ t,
      lift P.wing.axis α (G.l t) + lift Q.wing.axis β (G.r t) - z < -min G.margin (1/4)

theorem barrier (I : SingleCut.Instance k) :
    ∃ G : Design I, (∀ i j, guard I G i j → vacant I i j) ∧
      (∀ i, (row I G i).card ≤ 8) ∧ (∀ j, (column I G j).card ≤ 7) ∧
      G.margin = (Fintype.card (Pattern.Edge (links I)) : ℝ)⁻¹ / (4 * ((4*links I+2 : ℕ) : ℝ)) ∧
      ∀ {n m : ℕ} (e : A I ≃ Fin n) (f : B I ≃ Fin m) x y a b, wallTest G e f x y a b := by
  obtain ⟨G,unused,u,v,margin⟩ := design I
  refine ⟨G,unused,u,v,margin,?_⟩
  intro n m e f x y a b
  exact simultaneous G (zig e (Balance.left G x) a) (zig f (Balance.right G y) b)

#print axioms barrier
end
end TriangleTree.Comparisons
