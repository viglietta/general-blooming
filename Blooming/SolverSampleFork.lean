import SolverWingRemote
import SolverWingExposed
import KinematicSeparation

noncomputable section
namespace TriangleTree.FanSample.Junction
set_option maxHeartbeats 500000

def Slice (e a b t q : ℝ) :=
  ∃ w x y z : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ a ≤ x ∧ x ≤ b ∧ |y| ≤ e ∧
    |z-1| ≤ e ∧ t = (1-w)*x+w*y ∧ q = w*z

variable {e a b c u t p q : ℝ}

theorem Slice.zero (s : Slice e a b t q) (small : e ≤ 1/2) (z : q = 0) :
    a ≤ t ∧ t ≤ b := by
  obtain ⟨w,x,y,v,_,_,l,h,_,f,rfl,rfl⟩ := s
  have g : 0 < v := by linarith only [small,(abs_le.mp f).1]
  rw [(mul_eq_zero.mp z).resolve_right g.ne',sub_zero,one_mul,zero_mul,add_zero]
  exact ⟨l,h⟩

theorem Slice.near (s : Slice e a u t q) (large : 1 ≤ u) (small : e ≤ 1/2) :
    0 ≤ u-t ∧ 0 ≤ q ∧ q ≤ 4*(u-t) ∧ q*(u-e) ≤ (u-t)*(1+e) := by
  obtain ⟨w,x,y,z,l,h,_,v,i,j,d,rfl⟩ := s
  have k := (abs_nonneg _).trans i
  have f : w*(u-e) ≤ u-t := by
    linarith only [d,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (abs_le.mp i).2 l]
  have B : 1/2 ≤ u-e := by linarith only [large,small]
  have A : w*z ≤ w*(1+e) := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp j).2]) l
  refine ⟨(mul_nonneg l (by linarith only [B])).trans f,
    mul_nonneg l (by linarith only [small,(abs_le.mp j).1]),?_,?_⟩
  · linarith only [f,A,l,mul_le_mul_of_nonneg_left small l,mul_le_mul_of_nonneg_left B l]
  linarith only [mul_le_mul_of_nonneg_right A (by linarith only [B] : 0 ≤ u-e),
    mul_le_mul_of_nonneg_right f (by linarith only [k] : 0 ≤ 1+e)]

theorem Slice.far (s : Slice e b c t p) (order : u ≤ b) (large : 1 ≤ u) (small : e ≤ 1/2) :
    0 ≤ p ∧ (u-t)*(1-e) ≤ p*(u+e) := by
  obtain ⟨w,x,y,z,l,h,r,_,i,j,d,rfl⟩ := s
  have k := (abs_nonneg _).trans i
  have f : u-t ≤ w*(u+e) := by
    linarith only [d,mul_le_mul_of_nonneg_left (order.trans r) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (abs_le.mp i).1 l]
  have A : w*(1-e) ≤ w*z := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp j).1]) l
  refine ⟨mul_nonneg l (by linarith only [small,(abs_le.mp j).1]),?_⟩
  linarith only [mul_le_mul_of_nonneg_right A (by linarith only [k,large] : 0 ≤ u+e),
    mul_le_mul_of_nonneg_right f (by linarith only [small] : 0 ≤ 1-e)]

theorem difference (i : Slice e b c t p) (j : Slice e a u t q)
    (order : u ≤ b) (large : 1 ≤ u) (pos : 0 ≤ e) (small : e ≤ 1/2) :
    0 ≤ u-t ∧ 0 ≤ p ∧ 0 ≤ q ∧ q ≤ 4*(u-t) ∧ q-p ≤ 10*e*(u-t) := by
  obtain ⟨l,h,k,v⟩ := j.near large small
  obtain ⟨g,w⟩ := i.far order large small
  refine ⟨l,g,h,k,?_⟩
  rcases le_total q p with r|r
  · exact (sub_nonpos.mpr r).trans (by positivity)
  have m := mul_le_mul_of_nonneg_left (show 1 ≤ u+e by linarith only [large,pos])
    (sub_nonneg.mpr r)
  linarith only [v,w,m,mul_le_mul_of_nonneg_right k pos]

#print axioms difference
end TriangleTree.FanSample.Junction
