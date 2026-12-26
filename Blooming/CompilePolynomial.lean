import CompileCostPairs
import CompileCostPins
import CompileLengthWord
namespace FiniteDrawing.Compile
open Sweep Occurrence SaddleShell Complexity

def eqCost (n : ℕ) := timesAll n (timesAll n 5)
def rigCost (n : ℕ) := timesAll n (timesAll n (timesAll n 1))
def keepCost (n : ℕ) := twins n (fourCost n 5)
def safeCost (n : ℕ) := twins n (impCost n (impCost n (lawCost n)))
def targetCost (n : ℕ) := twins n (fourCost n 25)
def branchCost (s : Bool) (n : ℕ) :=
  if s then 1 + eqCost n + (1 + keepCost n + (1 + safeCost n + targetCost n))
  else 1 + keepCost n + safeCost n
def spaceCost (s : Bool) (n : ℕ) :=
  1 + pinCost n + (1 + rigCost n + (1 + rigCost n + branchCost s n))
def endpointCost (n : ℕ) := 1 + pinCost n + eqCost n
def budget (s : Bool) (n : ℕ) := spaceCost s n + endpointCost n + endpointCost n

theorem end_cost (x : Binary.File) (t : Bool) :
    Cost (short (width x) termCap) (endpointCost (width x)) ((file x).ends t) := by
  have h := cost_more (pins_cost x) (show 25 ≤ termCap by decide)
  have g (t : Bool) := cost_more (equal_cost x (pinned_pure (b:=width x) x t)
    (moving_pure x)) (show 5 ≤ termCap by decide)
  cases t
  · exact h.both (g false)
  · exact h.both (g true)

theorem space_cost (x : Binary.File) (r : ContactPolicy) (s : Bool) :
    Cost (short (width x) termCap) (spaceCost s (width x)) ((file x).space r s) := by
  have pins' := cost_more (pins_cost x) (show 25 ≤ termCap by decide)
  have ha := pinned_pure (b:=width x) x false
  have hc := pinned_pure (b:=width x) x true
  have hy := moving_pure (b:=width x) x
  have rb := cost_more (rigid_cost x ha hc) (show 73 ≤ termCap by decide)
  have ry := cost_more (rigid_cost x ha hy) (show 73 ≤ termCap by decide)
  have e := cost_more (equal_cost x ha hy) (show 5 ≤ termCap by decide)
  have k := keep_cost ha hc hy
  have a := safe_cost ha hy r
  have t := target_cost ha hc hy
  cases s
  · exact pins'.both (rb.both (ry.both (k.both a)))
  · exact pins'.both (rb.both (ry.both (e.either (k.both (a.both t)))))

theorem blocks (r : ContactPolicy) (s : Bool) (x : Binary.File) :
    EncodedSize.blocks r s x (width x) termCap (budget s (width x)) := by
  have e := end_cost x false
  have f := end_cost x true
  have g := space_cost x r s
  exact ⟨g.terms,e.terms,f.terms,Nat.add_le_add (Nat.add_le_add g.size e.size) f.size⟩

open PolynomialBound
private theorem allpoly {f : ℕ → ℕ} (h : PolynomialBound f) :
    PolynomialBound (fun n => timesAll n (f n)) :=
  (constant 2).add (identity.mul ((constant 1).add h))
private theorem twinspoly {f : ℕ → ℕ} (h : PolynomialBound f) :
    PolynomialBound (fun n => twins n (f n)) :=
  allpoly (allpoly (((constant 22).mul ((constant 1).add h)).pow (2^18)))
private theorem hullpoly : PolynomialBound hullCost :=
  (constant 1).add (((constant 16).mul (identity.add (constant 1))).pow 7)
private theorem imppoly {f : ℕ → ℕ} (h : PolynomialBound f) :
    PolynomialBound (fun n => impCost n (f n)) :=
  ((constant 2).add hullpoly).add h
private theorem fourpoly (m : ℕ) : PolynomialBound (fun n => fourCost n m) :=
  imppoly (imppoly (imppoly (imppoly (constant m))))

theorem budget_polynomial (s : Bool) : PolynomialBound (budget s) := by
  have one := constant 1
  have h : PolynomialBound (fun n => timesAll 2 (13*n)) :=
    (constant 2).add ((constant 2).mul (one.add ((constant 13).mul identity)))
  have pin : PolynomialBound pinCost := allpoly (allpoly
    ((constant 2).add ((constant 3).mul (one.add h))))
  have e : PolynomialBound eqCost := allpoly (allpoly (constant 5))
  have ep : PolynomialBound endpointCost := (one.add pin).add e
  have rig : PolynomialBound rigCost := allpoly (allpoly (allpoly one))
  have u : PolynomialBound uniqCost := allpoly ((constant 2).add hullpoly)
  have law : PolynomialBound lawCost :=
    ((constant 2).add u).add (((constant 2).add u).add (constant 5))
  have safe : PolynomialBound safeCost := twinspoly (imppoly (imppoly law))
  have keep : PolynomialBound keepCost := twinspoly (fourpoly 5)
  have t : PolynomialBound targetCost := twinspoly (fourpoly 25)
  have br : PolynomialBound (branchCost s) := by
    cases s
    · exact (one.add keep).add safe
    · exact (one.add e).add ((one.add keep).add ((one.add safe).add t))
  have sp : PolynomialBound (spaceCost s) :=
    (one.add pin).add ((one.add rig).add ((one.add rig).add br))
  exact (sp.add ep).add ep

theorem polynomial_length (r : ContactPolicy) (s : Bool) :
    ∃ p, PolynomialBound p ∧ ∀ w : Word, (compile r s w).length ≤ p w.length :=
  EncodedSize.polynomial_output r s PolynomialBound.identity
    (PolynomialBound.constant termCap) (budget_polynomial s) (blocks r s)

#print axioms blocks
#print axioms polynomial_length
end FiniteDrawing.Compile
