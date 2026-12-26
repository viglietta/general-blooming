import SolverWingTable

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed SaddleMount
open TriangleTree.Comparisons
open scoped Classical
namespace Profile
variable {k : ℕ} {I : SingleCut.Instance k}

def penalty (p : Profile) (t : ℝ) := p.Covers t ∧ p.height t ≤ -1/64

theorem penalties {d : ℝ} {i : A I} {j : B I} {s t : ℝ}
    (hit : ¬ miss (rect (Twelve.padded I) (Twelve.selector I) (Twelve.marked I) i j) s t) :
    penalty (station d i j).1 t ∧ penalty (station d i j).2 s := by
  unfold miss at hit
  push Not at hit
  obtain ⟨a,b,e,r,u⟩ := hit
  unfold station
  rw [e]
  exact ⟨band_ok _ _ t u.1,band_ok _ _ s r⟩

theorem ends {G : Design I} (unused : ∀ i j, guard I G i j → vacant I i j)
    {d : ℝ} (h : d ≤ 3) :
    (∀ i, ∃ j, occupied I G i j ∧ good (station d i j) ∧
      ∀ y, occupied I G i y → orderR I y ≤ orderR I j) ∧
    (∀ j, ∃ i, occupied I G i j ∧ good (station d i j) ∧
      ∀ x, occupied I G x j → orderL I x ≤ orderL I i) := by
  constructor
  · intro i
    obtain ⟨j,live,w,last⟩ := endL G i
    exact ⟨j,live,terminal_site G unused h w,last⟩
  · intro j
    obtain ⟨i,live,w,last⟩ := endR G j
    exact ⟨i,live,terminal_site G unused h w,last⟩

#print axioms penalties
#print axioms ends
end Profile
end TriangleTree.Crossing
