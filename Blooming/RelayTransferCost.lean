import RelayTransfer

namespace FreeNet.RelayTransfer
open Complexity Source Source.Marked
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList_length)

theorem left_count (X : Type) [Fintype X] :
    Fintype.card (L X) = Fintype.card X + 5 := by
  let f : L X → X ⊕ Fin 5
    | .x i => .inl i
    | .s => .inr 0
    | .t => .inr 1
    | .u => .inr 2
    | .v => .inr 3
    | .w => .inr 4
  have hf : Function.Bijective f := by
    constructor
    · intro i j; cases i <;> cases j <;> simp [f]
    · rintro (i|k)
      · exact ⟨.x i,rfl⟩
      fin_cases k
      · exact ⟨.s,rfl⟩
      · exact ⟨.t,rfl⟩
      · exact ⟨.u,rfl⟩
      · exact ⟨.v,rfl⟩
      · exact ⟨.w,rfl⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f hf)

theorem right_count (X : Type) [Fintype X] :
    Fintype.card (R X) = Fintype.card X + 3 := by
  let f : R X → X ⊕ Fin 3
    | .b i => .inl i
    | .g => .inr 0
    | .p => .inr 1
    | .q => .inr 2
  have hf : Function.Bijective f := by
    constructor
    · intro i j; cases i <;> cases j <;> simp [f]
    · rintro (i|k)
      · exact ⟨.b i,rfl⟩
      fin_cases k
      · exact ⟨.g,rfl⟩
      · exact ⟨.p,rfl⟩
      · exact ⟨.q,rfl⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f hf)

variable {n : ℕ} (I : SingleCut.Instance n)

theorem pin_count :
    Fintype.card (Pin (E I) (V I)) =
      8 * Fintype.card (Edges I) * Fintype.card (Gates I) +
        Fintype.card (Edges I) + Fintype.card (Gates I) + 8 := by
  change Fintype.card (L (E I) ⊕ R (V I)) = _
  rw [Fintype.card_sum,left_count,right_count]
  unfold E V
  rw [Relay.edge_count,Relay.row_count]
  ring

theorem table_size :
    Fintype.card (Edges I) + Fintype.card (Gates I) ≤ 16*(Wire.wiring I).length := by
  have a := encodeList_length (I.problem.variables.map fun i => Wire.startWord I (.inl i))
  have b := encodeList_length ((List.finRange I.problem.cnf.length).map (Wire.blockSpec I))
  have v : I.problem.variables.length = n+2 := by
    simp [SingleCut.Instance.problem,SingleCut.Instance.vars]
  rw [List.length_map,v] at a
  rw [List.length_map,List.length_finRange] at b
  rw [edges_card,gates_card,Wire.wiring,pairWords_length]
  omega

def pinLimit (m : ℕ) := 512*m*m + 16*m + 8

theorem pinLimit_poly : PolynomialBound pinLimit := by
  have c := PolynomialBound.constant
  have i := PolynomialBound.identity
  exact ((((c 512).mul i).mul i).add ((c 16).mul i)).add (c 8)

theorem pinLimit_mono : Monotone pinLimit := by
  intro a b h
  unfold pinLimit
  gcongr

private theorem quadratic (e g m : ℕ) (h : e + g ≤ 16*m) :
    8*e*g + e + g + 8 ≤ pinLimit m := by
  unfold pinLimit
  have h2 := Nat.mul_le_mul h h
  nlinarith [sq_nonneg ((e:ℤ)-g)]

theorem pin_bound :
    Fintype.card (Pin (E I) (V I)) ≤ pinLimit (Wire.wiring I).length := by
  rw [pin_count]
  exact quadratic _ _ _ (table_size I)

#print axioms pin_count
#print axioms pinLimit_poly
#print axioms pin_bound
end FreeNet.RelayTransfer
