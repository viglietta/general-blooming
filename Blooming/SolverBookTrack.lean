import SolverWingChain
import SolverWingWeights
import DividerSpace

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

variable {E : Type} [Fintype E] {n : ℕ} {r s : ℝ}

def mass (p : E → ℝ) (rank : E → ℕ) (i : ℕ) : ℝ :=
  ∑ e, if rank e = i then p e else 0

structure Incidence (E : Type) [Fintype E] (n : ℕ) where
  rank : E → ℕ
  p : E → ℝ
  pos : ∀ e, 0 < p e
  total : ∑ e, p e = 1
  valid : ∀ e, rank e < n
  cover : ∀ i < n, ∃ e, rank e = i

namespace Incidence
variable (G : Incidence E n)

theorem positive {i : ℕ} (u : i < n) : 0 < mass G.p G.rank i := by
  obtain ⟨e,h⟩ := G.cover i u
  refine sum_pos' (fun j _ => ?_) ⟨e,mem_univ _,?_⟩
  · split
    · exact (G.pos j).le
    exact le_rfl
  rw [ite_eq_left h]
  exact G.pos e

theorem initial_sum (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range k, mass G.p G.rank i * f i =
      ∑ e, if G.rank e < k then G.p e * f (G.rank e) else 0 := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp

theorem unit : ∑ i ∈ range n, mass G.p G.rank i = 1 := by
  simpa [G.valid,G.total] using G.initial_sum n (fun _ => 1)

theorem ordered (S : Space r n) (a : s*s = 1) (i j : ℕ) (l : i < j) (h : j < n) :
    interceptAt r s i < interceptAt r s j := by
  have d : (i:ℝ)+1 ≤ j := by exact_mod_cast l
  linarith only [d,abs_le.mp (S.aim a (l.trans h)),abs_le.mp (S.aim a h)]

def track (S : Space r n) (a : s*s = 1) : Balance.Chain n where
  line := interceptAt r s
  w := mass G.p G.rank
  positive _ u := G.positive u
  sum := G.unit
  ordered := ordered S a

#print axioms initial_sum
#print axioms track
end Incidence
end TriangleTree.Book.Attach
