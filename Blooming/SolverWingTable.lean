import SolverWingProfile

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed SaddleMount
open TriangleTree.Comparisons
open scoped Classical
namespace Profile

def band (a b : Band) :=
  if b = full ∧ a = top then tilt false
  else if b = full ∧ a = bot then tilt true
  else regular a

theorem band_ok (a b : Band) : (band a b).Logical a := by
  unfold band
  split
  · rename_i h
    rw [h.2]
    exact wall_test false
  split
  · rename_i h
    rw [h.2]
    exact wall_test true
  exact ordinary a

theorem full_ok (b : Band) : (band full b).Terminal := by
  unfold band
  split
  · exact tilt_ok false
  split
  · exact tilt_ok true
  exact wide_ok (by norm_num)

theorem pair_ok (b : Bool) :
    (band (FreeNet.Distributed.wall b) full).Terminal := by
  have h : bot ≠ top := fun e => by have := congrArg Band.lo e; norm_num [top,bot] at this
  cases b
  · simpa [band,FreeNet.Distributed.wall] using tilt_ok false
  · simpa [band,FreeNet.Distributed.wall,h] using tilt_ok true

def profiles (d : ℝ) : Box → Profile × Profile
  | none => (wide d,wide d)
  | some (a,b) => (band b a,band a b)

variable {k : ℕ} {I : SingleCut.Instance k}
def station (d : ℝ) (i : A I) (j : B I) :=
  profiles d (rect (Twelve.padded I) (Twelve.selector I) (Twelve.marked I) i j)

def good (p : Profile × Profile) := p.1.Terminal ∧ p.2.Terminal

theorem terminal_site (G : Design I)
    (unused : ∀ i j, guard I G i j → vacant I i j)
    {d : ℝ} (h : d ≤ 3) {i : A I} {j : B I} (a : guard I G i j ∨ broad i j) :
    good (station d i j) := by
  unfold station
  rcases a with t | ⟨c,t|t⟩
  · have e := unused i j t
    unfold vacant at e
    rw [e]
    exact ⟨wide_ok h,wide_ok h⟩
  · rw [t]
    exact ⟨full_ok _,pair_ok c⟩
  · rw [t]
    exact ⟨pair_ok c,full_ok _⟩

#print axioms terminal_site
end Profile
end TriangleTree.Crossing
