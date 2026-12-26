import SolverWingResponse

namespace TriangleTree.Balance
open SaddleMount.AcyclicStress Finset
noncomputable section

variable {E L R X : Type} [Fintype E]

theorem left_onto (G : Guards E L R) (i : L) (j : R) : ∃ e, G.l e = i := by
  obtain ⟨_,_,w⟩ := G.connected (.inr j) (.inl i)
  cases w with
  | backward e _ => exact ⟨e,rfl⟩

theorem right_onto (G : Guards E L R) (i : L) (j : R) : ∃ e, G.r e = j := by
  obtain ⟨_,_,w⟩ := G.connected (.inl i) (.inr j)
  cases w with
  | forward e _ => exact ⟨e,rfl⟩

theorem has_edge (G : Guards E L R) : Nonempty E := by
  by_contra! e
  have h := G.mass
  have empty : (univ : Finset E) = ∅ := by ext i; exact isEmptyElim i
  rw [empty,sum_empty] at h
  exact zero_ne_one h

variable [DecidableEq X]

def weights (p : E → ℝ) (pick : E → X) (i : X) :=
  ∑ e, if pick e = i then p e else 0

theorem positive {p : E → ℝ} {pick : E → X} (pos : ∀ e, 0 < p e)
    (onto : Function.Surjective pick) (i : X) : 0 < weights p pick i := by
  obtain ⟨e,eq⟩ := onto i
  refine sum_pos' (fun f _ => ?_) ⟨e,mem_univ _,?_⟩
  · split
    · exact (pos f).le
    · exact le_rfl
  · rw [ite_eq_left eq]
    exact pos _

theorem aggregate [Fintype X] (p : E → ℝ) (pick : E → X) (f : X → ℝ) :
    ∑ e, p e * f (pick e) = ∑ i, weights p pick i * f i := by
  simp only [weights,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i e => if pick e = i then p e * f i else 0)]
  simp

variable [DecidableEq L] [DecidableEq R]

def left (G : Guards E L R) (x : L → ℝ) : Stations L where
  atX := x
  w := weights G.p G.l
  pos := positive (fun e => G.pos.trans_le (G.floor e)) (fun i =>
    (has_edge G).elim fun e => left_onto G i (G.r e))

def right (G : Guards E L R) (x : R → ℝ) : Stations R where
  atX := x
  w := weights G.p G.r
  pos := positive (fun e => G.pos.trans_le (G.floor e)) (fun j =>
    (has_edge G).elim fun e => right_onto G (G.l e) j)

#print axioms left
#print axioms right
#print axioms aggregate
end
end TriangleTree.Balance
