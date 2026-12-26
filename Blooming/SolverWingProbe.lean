import SolverWingMean

namespace TriangleTree.Balance.Stations
open SaddleMount.AcyclicStress Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] (A : Stations X)
    {S U : Finset X}

omit [DecidableEq X] [Fintype X] in
private theorem weighted_div (S : Finset X) (f : X → ℝ) (b : ℝ) :
    (∑ i ∈ S, f i) / b = ∑ i ∈ S, f i / b := by
  simp only [div_eq_mul_inv,sum_mul]

def probe (ne : S.Nonempty) : Probe X where
  weight i := if i ∈ S then A.w i / A.mass S else 0
  nonneg i := by
    split
    · exact div_nonneg (A.pos i).le (A.positive S ne).le
    · exact le_rfl
  mass := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,← weighted_div]
    exact div_self (A.positive S ne).ne'

theorem read (ne : S.Nonempty) (f : X → ℝ) :
    (A.probe ne).read f = (∑ i ∈ S, A.w i * f i) / A.mass S := by
  unfold Probe.read
  simp only [probe,ite_mul,zero_mul,div_mul_eq_mul_div]
  rw [← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,← weighted_div]

theorem inside (ne : S.Nonempty) (sub : S ⊆ U) :
    (A.probe ne).read (A.axis U) = A.mean U - A.mean S := by
  rw [A.read ne,div_eq_iff (A.positive S ne).ne']
  calc
    _ = ∑ i ∈ S, A.w i * (A.mean U - A.atX i) :=
      sum_congr rfl (fun i hi => by rw [axis,ite_eq_left (sub hi)])
    _ = _ := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      rw [mul_comm (A.mean U - A.mean S),mul_sub,A.moment S ne]
      rfl

theorem contains (ne : S.Nonempty) (nu : U.Nonempty) (sub : U ⊆ S) :
    (A.probe ne).read (A.axis U) = 0 := by
  rw [A.read ne,← sum_subset sub (by
    intro i _ no
    rw [axis,ite_eq_right no,mul_zero]),A.centered U nu,zero_div]

theorem outside (ne : S.Nonempty) (dis : Disjoint S U) :
    (A.probe ne).read (A.axis U) = 0 := by
  rw [A.read ne,sum_eq_zero,zero_div]
  intro i hi
  rw [axis,ite_eq_right (disjoint_left.mp dis hi),mul_zero]

theorem balance (ne : S.Nonempty) : ∑ i, A.w i * A.axis S i = 0 := by
  rw [← sum_subset (subset_univ S) (by
    intro i _ no
    rw [axis,ite_eq_right no,mul_zero])]
  exact A.centered S ne

#print axioms inside
#print axioms contains
#print axioms outside
#print axioms balance
end
end TriangleTree.Balance.Stations
