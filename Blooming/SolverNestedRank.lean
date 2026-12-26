import SolverNestedBranch

namespace Bridge.Workspace.Descent.Network.Frame
open Complexity
noncomputable section
variable {X : Type} {G : Network X} (q : G.Frame)

def localRank := q.depth * (G.cap q.x + 1) + q.wait
def band (k : ℕ) := (k + 1) * (k + 1)
def rank :=
  if G.rank q.x = 0 then 0 else
    (G.rank q.x - 1) * band (G.cap q.x) + q.localRank + 1

theorem wait_le : q.wait ≤ G.cap q.x :=
  (Nat.sub_le _ _).trans (G.size q.x)

theorem local_le : q.localRank + 1 ≤ band (G.cap q.x) := by
  have depth := q.depth_le.trans (G.size q.x)
  have a := Nat.mul_le_mul_right (G.cap q.x + 1) depth
  have b := q.wait_le
  unfold localRank band
  rw [Nat.succ_mul]
  omega

theorem rank_bound : q.rank ≤ G.rank q.x * band (G.cap q.x) := by
  unfold rank
  split
  · exact Nat.zero_le _
  · rename_i pos
    have e : G.rank q.x * band (G.cap q.x) =
        (G.rank q.x - 1) * band (G.cap q.x) + band (G.cap q.x) := by
      rw [← Nat.succ_mul,show (G.rank q.x-1).succ = G.rank q.x by omega]
    have h := q.local_le
    omega

theorem base (e : q.rank = 0) : q.gate false false = q.result := by
  by_cases h : G.rank q.x = 0
  · simp [gate,result,h]
  · simp [rank,h] at e

theorem cap_le (b : Bool) : G.cap (q.child b).x ≤ G.cap q.x := by
  unfold child
  split
  · exact le_rfl
  · rename_i h
    split
    · exact G.keep q.x q.a q.b (Nat.pos_of_ne_zero h)
    · split <;> exact le_rfl

theorem down (b : Bool) : (q.child b).rank ≤ q.rank - 1 := by
  unfold child
  split
  · rename_i h
    simp [rank,h]
  · rename_i h
    have e : q.rank - 1 = (G.rank q.x - 1) * band (G.cap q.x) + q.localRank := by
      rw [rank,ite_eq_right h,Nat.add_sub_cancel]
    rw [e]
    split
    · apply le_trans (rank_bound _)
      apply le_trans _ (Nat.le_add_right _ _)
      have a := G.smaller q.x q.a q.b (Nat.pos_of_ne_zero h)
      have c := Nat.succ_le_succ (G.keep q.x q.a q.b (Nat.pos_of_ne_zero h))
      exact Nat.mul_le_mul (show G.rank (G.call q.x q.a q.b) ≤ G.rank q.x - 1 by omega)
        (Nat.mul_le_mul c c)
    · rename_i depth
      split
      · rename_i extra
        have ew := q.extend_wait b extra
        rw [rank,ite_eq_right (show G.rank (q.extend b extra).x ≠ 0 from h)]
        change (G.rank q.x - 1) * band (G.cap q.x) +
          (q.depth * (G.cap q.x + 1) + (q.extend b extra).wait) + 1 ≤ _
        unfold localRank
        omega
      · rw [rank,ite_eq_right (show G.rank (q.half b).x ≠ 0 from h)]
        have sm := (q.half b).wait_le
        change (q.half b).wait ≤ G.cap q.x at sm
        have d : q.depth * (G.cap q.x + 1) =
            (q.depth-1) * (G.cap q.x + 1) + (G.cap q.x + 1) := by
          rw [← Nat.succ_mul,show (q.depth-1).succ = q.depth by omega]
        change (G.rank q.x - 1) * band (G.cap q.x) +
          ((q.depth-1) * (G.cap q.x + 1) + (q.half b).wait) + 1 ≤ _
        unfold localRank
        omega

#print axioms rank_bound
#print axioms down
end
end Bridge.Workspace.Descent.Network.Frame
