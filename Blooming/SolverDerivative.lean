import SolverDegreeBound
import SolverCritical

namespace FiniteDrawing.FiniteZero.Diff
open LeanCanny.ETR Filter Topology

def term (i : ℕ) : Term → Term
  | .const _ => .const 0
  | .var j => .const (if j = i then 1 else 0)
  | .add p q => .add (term i p) (term i q)
  | .mul p q => .add (.mul (term i p) q) (.mul p (term i q))

theorem arity (i : ℕ) (p : Term) : (term i p).arity ≤ p.arity := by
  induction p <;> simp only [term,Term.arity] <;> omega

theorem divided (i : ℕ) (p : Term) (u : ℕ → ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = (term i p).eval u ∧
      ∀ t, p.eval (Slope.axis i u t) = p.eval u + t * q t := by
  induction p with
  | const a =>
    exact ⟨fun _ => 0,continuous_const,by simp [term,Term.eval],fun _ => by simp [Term.eval]⟩
  | var j =>
    refine ⟨fun _ => if j = i then 1 else 0,continuous_const,?_,?_⟩
    · by_cases e : j = i <;> simp [term,Term.eval,e]
    · intro t
      by_cases e : j = i <;> simp [Term.eval,Slope.axis,e]
  | add p q hp hq =>
    obtain ⟨r,c,a,v⟩ := hp
    obtain ⟨s,d,b,w⟩ := hq
    refine ⟨fun t => r t + s t,c.add d,?_,?_⟩
    · simp only [a,b,term,Term.eval]
    · intro t
      simp only [Term.eval,v,w]
      ring
  | mul p q hp hq =>
    obtain ⟨r,c,a,v⟩ := hp
    obtain ⟨s,d,b,w⟩ := hq
    refine ⟨fun t => r t * (q.eval u + t * s t) + p.eval u * s t,
      (c.mul (continuous_const.add (continuous_id.mul d))).add (continuous_const.mul d),?_,?_⟩
    · simp only [zero_mul,add_zero,a,b,term,Term.eval]
    · intro t
      simp only [Term.eval,v,w]
      ring

theorem unique {g h : ℝ → ℝ} (c : Continuous g) (d : Continuous h)
    (e : ∀ t, t * g t = t * h t) : g 0 = h 0 := by
  apply sub_eq_zero.mp
  apply Slope.minimum (c.sub d)
  exact Eventually.of_forall fun t => by
    change 0 ≤ t * (g t - h t)
    rw [mul_sub,e,sub_self]

variable {ι : Type} {d : ℕ} {v : (ι → ℝ) → ℕ → ℝ} {p : Term}
theorem degree {i : ℕ} {j : ι} (hp : Degree d (fun z => p.eval (v z)))
    (h : ∀ z t, v (Slope.axis j z t) = Slope.axis i (v z) t) :
    Degree d (fun z => (term i p).eval (v z)) := by
  obtain ⟨q,hq,cq,eq⟩ := Slope.divided hp j
  have eqn : (fun z => q z 0) = fun z => (term i p).eval (v z) := by
    funext z
    obtain ⟨r,cr,a,b⟩ := divided i p (v z)
    refine (unique (cq z) cr ?_).trans a
    intro t
    apply add_left_cancel (a:=p.eval (v z))
    rw [← eq,← b,h]
  rwa [← eqn]

#print axioms arity
#print axioms divided
#print axioms degree
end FiniteDrawing.FiniteZero.Diff
