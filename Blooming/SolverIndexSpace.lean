import SolverIndexCoefficient
import SolverPolyPick

namespace FiniteDrawing.FiniteZero.Thom
open Bridge Bridge.Workspace Complexity Finset
noncomputable section
open scoped Classical

variable {X : Type} {s : X → Word} {D : X → ℕ} {P Q : X → Poly}

theorem PolyAccess.index_space (hp : PolyAccess s P) (hq : PolyAccess s Q)
    (hd : Short s D) (dp : ∀ x, natDegree (P x) ≤ D x) (dq : ∀ x, natDegree (Q x) ≤ D x)
    (nz : ∀ x, P x ≠ 0) {I : Poly → Poly → ℤ} (law : IndexLaws I) :
    ExactInt s (fun x => I (P x) (Q x)) := by
  have deg := hp.degree hd dp
  obtain ⟨w,hw,e⟩ := deg
  have ctx := Countdown.first s
  have idx := Short.ofWord (Countdown.second s)
  have p := hp.lift Prod.fst ctx
  have q := hq.lift Prod.fst ctx
  have d := hd.lift Prod.fst ctx
  have le (a : X × Word) := dp a.1
  have bound (a : X × Word) := dq a.1
  obtain ⟨S,V,hs,hv,pick⟩ := p.pick q d idx le bound
  have skip := p.skipped q d idx le bound
  have val := contribution_space p hs hv d idx le pick skip
  let z (x : X) (t : ℕ) := (x,counter (w x).length t)
  let j (x : X) (t : ℕ) := Controller.value (z x t).2
  have fam : IntFamily s (fun x t =>
      contribution (P x) (Q x) (j x t) (S (z x t)) (V (z x t))) := by
    intro Y u x i hx hi
    exact val.lift (fun y => z (x y) (i y)) (hx.pair (hi.field (hw.unaryLength.lift x hx)))
  apply (fam.sum (hp.degree hd dp)).change
  intro x
  have ok (t : ℕ) (lt : t < natDegree (P x)) : j x t = t := by
    exact counter_value (lt.trans ((e x).symm.trans_lt (counter_bound (w x))))
  have chosen (t : ℕ) (lt : t < natDegree (P x)) :
      Pick (P x) (Q x) t (S (z x t)) (V (z x t)) := by
    have a : Pick (P x) (Q x) (j x t) (S (z x t)) (V (z x t)) := pick (z x t)
    rw [ok t lt] at a
    exact a
  rw [index_sum law (nz x) chosen]
  exact sum_congr rfl fun t ht => by rw [ok t (mem_range.mp ht)]

#print axioms PolyAccess.index_space
end
end FiniteDrawing.FiniteZero.Thom
