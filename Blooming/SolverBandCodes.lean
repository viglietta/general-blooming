import SolverBandNodes
import SolverEnumeration

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep
open Emit (ones)
noncomputable section

private def pairFin {m n : ℕ} (x : Fin m) (y : Fin n) : Fin (m*n) :=
  ⟨x.val*n+y.val,by
    apply lt_of_lt_of_le (Nat.add_lt_add_left y.isLt (x.val*n))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ x.isLt⟩

private theorem pairFin_parts {m n : ℕ} (x : Fin m) (y : Fin n) :
    (pairFin x y).val / n = x.val ∧ (pairFin x y).val % n = y.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt y.isLt
  simp only [pairFin]
  rw [Nat.add_comm (x.val*n),Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt y.isLt,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt y.isLt]
  exact ⟨rfl,rfl⟩

private theorem pairFin_inj {m n : ℕ} {a c : Fin m} {b d : Fin n}
    (h : pairFin a b = pairFin c d) : a = c ∧ b = d := by
  have parts := pairFin_parts a b
  rw [h,(pairFin_parts c d).1,(pairFin_parts c d).2] at parts
  exact ⟨Fin.ext parts.1.symm,Fin.ext parts.2.symm⟩

def nodeBound (n N D : ℕ) := SignHash.width D * SignHash.width D * tagBound n N + 2

def tagField (n N v : ℕ) := (v-2) % tagBound n N

def highField (n N D v : ℕ) := ((v-2) / tagBound n N) % SignHash.width D

def lowField (n N D v : ℕ) := ((v-2) / tagBound n N) / SignHash.width D

section Code
variable {n M N D : ℕ} {P h : Term} {g : Fin n → Polar.Table} {q : Poly}

def bandCode (D : ℕ) (b : Band q) : Fin (SignHash.width D * SignHash.width D) :=
  pairFin (cutIndex D q ⟨b.lo,b.lo_root⟩) (cutIndex D q ⟨b.hi,b.hi_root⟩)

theorem bandCode_injective (nz : q ≠ 0) (le : natDegree q ≤ D) :
    Function.Injective (bandCode (q:=q) D) := by
  intro b c e
  unfold bandCode at e
  obtain ⟨l,r⟩ := pairFin_inj e
  exact Band.ext (congrArg Subtype.val (cutIndex_injective nz le l))
    (congrArg Subtype.val (cutIndex_injective nz le r))

def nodeCode (D : ℕ) : Nodes P h M N g q → Fin (nodeBound n N D)
  | .inl false => ⟨0,by unfold nodeBound; omega⟩
  | .inl true => ⟨1,by unfold nodeBound; omega⟩
  | .inr ⟨b,j⟩ =>
    let z := pairFin (bandCode D b.val) j.val
    ⟨z.val+2,Nat.add_lt_add_right z.isLt 2⟩

theorem nodeCode_injective (nz : q ≠ 0) (le : natDegree q ≤ D) :
    Function.Injective (nodeCode D : Nodes P h M N g q → _) := by
  rintro (a | ⟨b,j⟩) (c | ⟨d,k⟩) e
  · have eq := congrArg Fin.val e
    cases a <;> cases c <;> simp [nodeCode] at eq ⊢
  · have eq := congrArg Fin.val e
    cases a <;> simp [nodeCode] at eq
  · have eq := congrArg Fin.val e
    cases c <;> simp [nodeCode] at eq
  · have p : pairFin (bandCode D b.val) j.val = pairFin (bandCode D d.val) k.val :=
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    obtain ⟨bc,tag⟩ := pairFin_inj p
    have bd : b = d := Subtype.ext (bandCode_injective nz le bc)
    subst d
    have jk : j = k := Subtype.ext tag
    subst k
    rfl

theorem nodeCode_fields (D : ℕ) (b : Span q) (j : usedTags P h M N g (mid b)) :
    let v := (nodeCode D (.inr ⟨b,j⟩ : Nodes P h M N g q)).val
    lowField n N D v = (cutIndex D q ⟨b.val.lo,b.val.lo_root⟩).val ∧
    highField n N D v = (cutIndex D q ⟨b.val.hi,b.val.hi_root⟩).val ∧
    tagField n N v = j.val.val := by
  simp only [nodeCode,lowField,highField,tagField,Nat.add_sub_cancel]
  rw [(pairFin_parts (bandCode D b.val) j.val).1,(pairFin_parts (bandCode D b.val) j.val).2]
  exact ⟨(pairFin_parts _ _).1,(pairFin_parts _ _).2,rfl⟩

theorem nodes_card (nz : q ≠ 0) (le : natDegree q ≤ D) :
    Nat.card (Nodes P h M N g q) ≤ nodeBound n N D := by
  have bd := Nat.card_le_card_of_injective _ (nodeCode_injective (P:=P) (h:=h) (M:=M)
    (N:=N) (g:=g) nz le)
  simpa using bd

def nodeBits {w : ℕ} (fit : nodeBound n N D ≤ 2^w) (a : Nodes P h M N g q) :
    Bridge.SourceSpace.Bits w :=
  FiniteDrawing.Signs.wordEquiv w (Fin.castLE fit (nodeCode D a))

theorem nodeBits_injective {w : ℕ} (fit : nodeBound n N D ≤ 2^w)
    (nz : q ≠ 0) (le : natDegree q ≤ D) :
    Function.Injective (nodeBits fit : Nodes P h M N g q → _) := by
  intro a b e
  have eq := congrArg Fin.val ((FiniteDrawing.Signs.wordEquiv w).injective e)
  exact nodeCode_injective nz le (Fin.ext eq)

end Code

variable {X : Type} {s : X → Word} {n N D : X → ℕ}

theorem nodeBound_space (hn : Space s (fun x => ones (n x))) (hN : Short s N)
    (hD : Short s D) : Short s (fun x => nodeBound (n x) (N x) (D x)) :=
  (((width_space hD).mul (width_space hD)).mul (tagBound_space hn hN)).add (Short.const s 2)

theorem nodeWidth (hn : Space s (fun x => ones (n x))) (hN : Short s N) (hD : Short s D) :
    ∃ w : X → ℕ, Space s (fun x => ones (w x)) ∧
      ∀ x, nodeBound (n x) (N x) (D x) < 2^(w x) :=
  (nodeBound_space hn hN hD).indexWidth

theorem nodeFields_space {v : X → ℕ} (hn : Space s (fun x => ones (n x)))
    (hN : Short s N) (hD : Short s D) (hv : Short s v) :
    Short s (fun x => lowField (n x) (N x) (D x) (v x)) ∧
    Short s (fun x => highField (n x) (N x) (D x) (v x)) ∧
    Short s (fun x => tagField (n x) (N x) (v x)) := by
  have a := hv.sub (Short.const s 2)
  have b := a.div (tagBound_space hn hN)
  exact ⟨b.div (width_space hD),b.rem (width_space hD),a.rem (tagBound_space hn hN)⟩

#print axioms nodeCode_fields
#print axioms nodeFields_space
#print axioms nodeCode_injective
#print axioms nodeBits_injective
#print axioms nodes_card
#print axioms nodeWidth

end
end Bridge.Workspace.Param
