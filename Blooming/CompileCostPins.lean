import CompileCost

namespace FiniteDrawing.Compile
open Sweep Occurrence FreeNet.Physical
variable {V A B : Type} {b k : ℕ}

theorem ops_short (x y p : V) (o : Op) :
    bounded b 25 (opGate (.var x) (.var y) (.var p) o) := by
  have g : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  rcases o with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [opGate,ratioGate,sqrtGate,gatePow,bounded,eq,ne,ge,lt,cover,short,Poly.sub,
      Poly.opp,nodes,small,g]

theorem pins_short (e : Formula) (w : Fin (Register.count e) → V) (h : Budget.payload e ≤ b) :
    bounded b 25 (pinTest e w) := by
  induction e with
  | literal s a c =>
    have g : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    have i := (Budget.literal_bound s a c).1.le.trans le
    have j := (Budget.literal_bound s a c).2.le.trans le
    cases s <;> simp [pinTest,pinOut,ratioGate,bounded,eq,ne,cover,short,Poly.sub,Poly.opp,
      nodes,small,i,j,g]
  | node o l r hl hr =>
    rw [Budget.payload] at h
    rw [pinTest]
    exact ⟨hl _ (by omega),hr _ (by omega),ops_short _ _ _ _⟩

theorem repeats {P : B → Prop} (l : List A) (g : A → Test B) (h : ∀ i, Cost P k (g i)) :
    Cost P (timesAll l.length k) (each l g) :=
  ⟨each_size l g (fun i => (h i).size),cover_each l g (fun i => (h i).terms)⟩

def pinCost (n : ℕ) := timesAll n (timesAll n (timesAll 3 (timesAll 2 (13*n))))
theorem pins_cost (x : Binary.File) : Cost (short (width x) 25) (pinCost (width x)) (pins x) := by
  apply repeatCost (rows x)
  intro d
  apply repeatCost (cols x d)
  intro j
  apply repeats [Axis.x,Axis.y,Axis.z]
  intro a
  apply repeats [false,true]
  intro t
  have hc := entry_bound x d j a t Register.count
  have ht := entry_bound x d j a t Budget.payload
  have h := Budget.file_bound x
  refine ⟨(pin_size _ _).trans (Nat.mul_le_mul_left _ ?_),pins_short _ _ ?_⟩ <;>
    unfold width <;> omega

#print axioms pins_cost
end FiniteDrawing.Compile
