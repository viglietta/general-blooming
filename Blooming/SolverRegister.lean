import SolverIteration
import SolverLabels

namespace Bridge.Workspace.Register
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
variable {X : Type} (s : X → Word) (f : X → ℕ → ℕ → ℕ) (w : X → Word)

abbrev State (X : Type) := X × Word × Word

def code (z : State X) := pairWords (s z.1) (pairWords z.2.1 z.2.2)
def width (x : X) := (w x).length + 2
def atTime (v : X → ℕ → ℕ) (x : X) (k : ℕ) : State X :=
  (x,counter (width w x) k,counter (width w x) (v x k))
def step (z : State X) : State X :=
  (z.1,counter z.2.1.length (Controller.value z.2.1 + 1),
    counter z.2.2.length (f z.1 (Controller.value z.2.1) (Controller.value z.2.2)))

variable (v : X → ℕ → ℕ) (n : X → ℕ)
theorem capacity (h : ∀ x, Controller.value (w x) = n x) (x) :
    n x + 2 < 2^width w x := by
  rw [← h x,width,pow_add]
  have b := counter_bound (w x)
  omega

theorem steps (h : ∀ x, Controller.value (w x) = n x)
    (go : ∀ x k, v x (k+1) = f x k (v x k)) (size : ∀ x k, k ≤ n x → v x k ≤ n x + 2)
    (x : X) (k : ℕ) (hk : k ≤ n x) :
    (step f)^[k] (atTime w v x 0) = atTime w v x k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have a := capacity w n h x
    have b := size x j (by omega)
    have e : j < 2^width w x := by omega
    rw [Function.iterate_succ_apply',ih (by omega),atTime,step]
    simp only [counter_length,counter_value e,counter_value (b.trans_lt a),atTime,go]

theorem loop (a : Space s w) (h : ∀ x, Controller.value (w x) = n x)
    (init : Space s (fun x => code s (atTime w v x 0)))
    (advance : Space (code s) (fun z => code s (step f z)))
    (go : ∀ x k, v x (k+1) = f x k (v x k)) (size : ∀ x k, k ≤ n x → v x k ≤ n x + 2) :
    Space s (fun x => counter (width w x) (v x (n x))) := by
  obtain ⟨c,k,p⟩ := a.length
  have lim := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (((PolynomialBound.constant 3).mul (PolynomialBound.power c k)).add
      (PolynomialBound.constant 8))
  have result := Space.iterate (s:=code s) (fun x => atTime w v x 0) (step f) w
    init advance a lim (by
      intro x j hj
      rw [h] at hj
      rw [steps f w v n h go size x j hj]
      simp only [code,atTime,pairWords_length,counter_length,width]
      have := p x
      omega)
  apply (result.map (secondWord_polyTime.comp secondWord_polyTime)).change
  intro x
  rw [Function.comp_apply,h,steps f w v n h go size x _ le_rfl,code,
    secondWord_pair,secondWord_pair]
  rfl

#print axioms loop
end Bridge.Workspace.Register
