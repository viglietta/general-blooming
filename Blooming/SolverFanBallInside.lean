import SolverFanBallDet
import SolverSampleFence

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open FanSample.Deck (vertices atPoint_mem)
variable {U V W P : Point} {a b c s t : ℝ}

private theorem scalar_eq (pos : 0 < t) (tot : a+b+c = t)
    {x y z d : ℝ} (h : t*d = a*x + b*y + c*z) :
    a/t*x + b/t*y + (1-a/t-b/t)*z = d := by
  have e : 1-a/t-b/t = c/t := by
    field_simp
    linarith only [tot]
  rw [e,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,
    ← h,mul_div_cancel_left₀ _ pos.ne']

theorem inside (u : U.2.2 = P.2.2) (v : V.2.2 = P.2.2) (w : W.2.2 = P.2.2)
    (n : s ≠ 0) (m : det U V W ≠ 0) (j : 0 ≤ s * det U V P)
    (k : 0 ≤ s * det V W P) (l : 0 ≤ s * det W U P) :
    P ∈ convexHull ℝ (vertices ⟨U,V,W⟩) := by
  let t := s * det U V W
  let a := s * det V W P
  let b := s * det W U P
  let c := s * det U V P
  have e : a+b+c = t := by
    unfold t a b c
    rw [trace U V W P,mul_add,mul_add]
  have p : 0 < t := lt_of_le_of_ne ((add_nonneg (add_nonneg k l) j).trans_eq e)
    (mul_ne_zero n m).symm
  let f : Face := ⟨U,V,W⟩
  let q : Weights := ⟨a/t,b/t⟩
  have h : q.a+q.b ≤ 1 := by
    change a/t+b/t ≤ 1
    rw [← add_div,div_le_iff₀ p,one_mul,← e]
    exact le_add_of_nonneg_right j
  have mem := atPoint_mem f (w:=q) (div_nonneg k p.le) (div_nonneg l p.le) h
  suffices g : f.atPoint q = P by rwa [← g]
  have r (L : Point) : t * test L P = a * test L U + b * test L V + c * test L W := by
    unfold t a b c
    rw [mul_assoc,trace_test]
    ring
  apply Prod.ext
  · apply scalar_eq p e (x:=U.1) (y:=V.1) (z:=W.1)
    simpa only [test,one_mul,zero_mul,zero_add,add_zero] using r (1,0,0)
  apply Prod.ext
  · apply scalar_eq p e (x:=U.2.1) (y:=V.2.1) (z:=W.2.1)
    simpa only [test,one_mul,zero_mul,zero_add,add_zero] using r (0,1,0)
  apply scalar_eq p e (x:=U.2.2) (y:=V.2.2) (z:=W.2.2)
  rw [u,v,w,← e]
  ring

#print axioms inside
end Fill
end TriangleTree.Book.Jacket
