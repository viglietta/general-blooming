import SolverTreeRooted

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {ι α : Type}

structure Patch (ι α : Type) extends Rooted ι where
  corners : ι → Set α
  tip : ι → α
  old : ∀ i, i ≠ root → ∀ x ∈ corners i, x ≠ tip i → x ∈ corners (parent i)
  fresh : ∀ i, i ≠ root → ∀ j, j ≠ i → rank j ≤ rank i → tip i ∉ corners j
  hinge : ∀ i, i ≠ root → ∃ x y, x ≠ y ∧ x ∈ corners i ∩ corners (parent i) ∧
    y ∈ corners i ∩ corners (parent i)

namespace Patch
variable (P : Patch ι α) {i j : ι} {x : α}

def pin (x : α) (i j : ι) := P.adj i j ∧ x ∈ P.corners i ∩ P.corners j

theorem drops_at (ne : i ≠ j) (r : P.rank j ≤ P.rank i) :
    i ≠ P.root := by
  intro e
  rw [e,P.small] at r
  have s := P.drops j (fun d => ne (e.trans d.symm))
  omega

theorem lift (ne : i ≠ j) (r : P.rank j ≤ P.rank i)
    (a : x ∈ P.corners i) (b : x ∈ P.corners j) :
    P.pin x i (P.parent i) := by
  have k := P.drops_at ne r
  exact ⟨P.step_up i k,a,P.old i k x a (fun t => P.fresh i k j ne.symm r (t ▸ b))⟩

theorem linked (i j : ι) (a : x ∈ P.corners i) (b : x ∈ P.corners j) :
    ReflTransGen (P.pin x) i j := by
  by_cases e : i = j
  · rw [e]
  rcases le_total (P.rank j) (P.rank i) with h|h
  · have k := P.lift e h a b
    exact .head k (linked (P.parent i) j k.2.2 b)
  have k := P.lift (Ne.symm e) h b a
  exact .tail (linked i (P.parent j) a k.2.2) ⟨Or.symm k.1,k.2.2,b⟩
termination_by P.rank i + P.rank j
decreasing_by
  · have l := P.drops i (P.drops_at e h)
    omega
  · have l := P.drops j (P.drops_at (Ne.symm e) h)
    omega

#print axioms linked
end Patch
end
end TriangleTree.Growth
