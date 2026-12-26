import SolverSampleFence
import SolverSampleRoll

noncomputable section
namespace TriangleTree.FanSample.Deck
open SaddleKin
set_option maxHeartbeats 340000

private theorem weighted (f : Face) (u v : Weights) {s t : ℝ} (e : s+t = 1) :
    s • f.atPoint u + t • f.atPoint v =
      f.atPoint ⟨s*u.a+t*v.a,s*u.b+t*v.b⟩ := by
  ext <;> simp only [Face.atPoint,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    linarith only [congrArg (· * f.hi.1) e,congrArg (· * f.hi.2.1) e,congrArg (· * f.hi.2.2) e]

theorem weights_of_hull {f : Face} {p : Pt} (m : p ∈ convexHull ℝ (vertices f)) :
    ∃ w : Weights, Closed w ∧ p = f.atPoint w := by
  suffices u : convexHull ℝ (vertices f) ⊆ {q | ∃ w : Weights, Closed w ∧ q = f.atPoint w} from u m
  refine convexHull_min ?_ ?_
  · rintro _ (e|e|e)
    · rw [e]
      exact ⟨⟨1,0⟩,by norm_num [Closed],by simp [Face.atPoint]⟩
    · rw [e]
      exact ⟨⟨0,1⟩,by norm_num [Closed],by simp [Face.atPoint]⟩
    rw [Set.mem_singleton_iff] at e
    rw [e]
    exact ⟨⟨0,0⟩,by norm_num [Closed],by simp [Face.atPoint]⟩
  rintro _ ⟨u,⟨a,b,c⟩,rfl⟩ _ ⟨v,⟨g,h,k⟩,rfl⟩ s t hs ht e
  refine ⟨_,⟨?_,?_,?_⟩,weighted _ u v e⟩
  · exact add_nonneg (mul_nonneg hs a) (mul_nonneg ht g)
  · exact add_nonneg (mul_nonneg hs b) (mul_nonneg ht h)
  change (s*u.a+t*v.a)+(s*u.b+t*v.b) ≤ 1
  linarith only [mul_le_mul_of_nonneg_left c hs,mul_le_mul_of_nonneg_left k ht,e]

#print axioms weights_of_hull
end TriangleTree.FanSample.Deck
