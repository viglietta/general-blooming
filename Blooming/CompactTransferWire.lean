import SourceEmit

namespace FreeNet.CompactTransfer
open Complexity Source Source.Marked Wire
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)

private theorem record_floor {α : Type} (f : α → Word) (k : ℕ)
    (h : ∀ x, k ≤ (f x).length) (xs : List α) :
    (2*k+1)*xs.length ≤ (encodeList (xs.map f)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (2*k+1)*(xs.length+1) ≤ (pairWords (f x) (encodeList (xs.map f))).length
    rw [pairWords_length,Nat.mul_succ]
    have := h x
    omega

variable {n : ℕ} (I : SingleCut.Instance n)

private theorem ports_floor (j : Clauses I) :
    42 ≤ (encodeList (ports.map fun p => startWord I (pin j p))).length := by
  apply record_floor _ 3 _ ports
  intro p
  simp only [startWord,signed,pin,edgeKey,List.length_cons,pairWords_length]
  omega

private theorem tests_floor (j : Clauses I) :
    50 ≤ (encodeList (tests.map (gateSpec I j))).length := by
  apply record_floor _ 2 _ tests
  intro t
  unfold gateSpec
  cases (net I).gate (j,t) <;> simp [encodeGate]

theorem block_floor (j : Clauses I) : 135 ≤ (blockSpec I j).length := by
  rw [blockSpec,pairWords_length]
  have := ports_floor I j
  have := tests_floor I j
  omega

theorem wiring_floor :
    10*(n+2)+1+271*I.problem.cnf.length ≤ (wiring I).length := by
  have h : ∀ i, 2 ≤ (startWord I (.inl i)).length := by
    intro i
    simp [startWord,signed,edgeKey]
  have a := record_floor (fun i => startWord I (.inl i)) 2 h I.problem.variables
  have b := record_floor _ _ (block_floor I) (List.finRange I.problem.cnf.length)
  have hv : I.problem.variables.length = n+2 := by
    simp [SingleCut.Instance.problem,SingleCut.Instance.vars]
  rw [hv] at a
  rw [List.length_finRange] at b
  rw [wiring,pairWords_length]
  omega

theorem table_capacity :
    Fintype.card (Edges I) + 25*Fintype.card (Gates I) + 8 ≤ (wiring I).length := by
  rw [edges_card,gates_card]
  have := wiring_floor I
  omega

#print axioms table_capacity
end FreeNet.CompactTransfer
