import SolverSampleClipFace

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Clip
open Deck (Pt)
variable {d : Side} {A B C P : V} {i a K k : ℝ} {m : ℕ}

variable (F : Chart m)

def nodes : Set Pt := {z | ∃ j, z = coords (F.corners j)}

theorem station (j : Fin (m+1)) : F.corners j.succ.succ = F.sample j := by
  simp [Chart.corners,extend]

theorem preceding (j : Fin (m+1)) : F.corners j.succ.castSucc = F.before j := by
  induction j using Fin.cases with
  | zero => rw [F.before_zero]; rfl
  | succ i => rw [F.before_succ]; exact station F i.castSucc

theorem node_plane (j : Fin (m+3)) : F.side.plane F.station F.tilt F.rise F.rate (F.corners j) := by
  induction j using Fin.cases with
  | zero => exact F.apex_plane
  | succ k =>
    induction k using Fin.cases with
    | zero => exact F.pivot_plane
    | succ i => rw [station]; exact F.sample_plane _

variable (z : cyclic F.side F.corners) (h : coords P ∈ convexHull ℝ (nodes F))

include z h

theorem first : 0 ≤ area F.side F.apex F.pivot P := by
  refine Deck.nonneg (linear (d:=F.side) (A:=F.apex) (B:=F.pivot)) ?_ h
  rintro _ ⟨j,rfl⟩
  induction j using Fin.cases with
  | zero => change 0 ≤ area _ F.apex F.pivot F.apex; simp [area]
  | succ i =>
    exact weak _ _ z (i:=0) (j:=(0:Fin (m+2)).succ) (k:=i.succ)
      (Fin.zero_le _) (Nat.succ_le_succ (Nat.zero_le i.val))

theorem last : area F.side F.apex (F.sample (Fin.last m)) P ≤ 0 := by
  apply neg_nonneg.mp
  refine Deck.nonneg (Deck.negative (linear (d:=F.side) (A:=F.apex)
    (B:=F.sample (Fin.last m)))) ?_ h
  rintro _ ⟨j,rfl⟩
  change 0 ≤ -area F.side F.apex (F.sample (Fin.last m)) (F.corners j)
  rw [← swap F.side F.apex (F.corners j) (F.sample (Fin.last m))]
  have t : j ≤ (Fin.last m).succ.succ := Nat.le_of_lt_succ j.isLt
  have u := weak _ _ z (Fin.zero_le j) t
  rw [station] at u
  exact u

theorem rim (j : Fin (m+1)) : 0 ≤ area F.side (F.before j) (F.sample j) P := by
  refine Deck.nonneg (linear (d:=F.side) (A:=F.before j) (B:=F.sample j)) ?_ h
  rintro _ ⟨i,rfl⟩
  change 0 ≤ area F.side (F.before j) (F.sample j) (F.corners i)
  rw [← preceding,← station]
  rcases le_or_gt i j.succ.castSucc with l|l
  · rw [cycle]
    exact weak _ _ z l j.succ.castSucc_lt_succ.le
  exact weak _ _ z j.succ.castSucc_lt_succ.le l

theorem contains : F.contains P := by
  have u : ∃ j, area F.side F.apex (F.sample j) P ≤ 0 := ⟨_,last F z h⟩
  let E := Finset.univ.filter (fun j => area F.side F.apex (F.sample j) P ≤ 0)
  obtain ⟨i,o⟩ := u
  have n : E.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,o⟩⟩
  let j := E.min' n
  have r := (Finset.mem_filter.mp (E.min'_mem n)).2
  have b : F.side.plane F.station F.tilt F.rise F.rate P := by
    have k : nodes F ⊆ {v | F.side.plane F.station F.tilt F.rise F.rate (SaddleKin.point v)} := by
      rintro _ ⟨i,rfl⟩
      exact node_plane F i
    exact convexHull_min k plane h
  have t : ∀ k : Fin (m+1), k < j → 0 < area F.side F.apex (F.sample k) P := by
    intro k l
    by_contra! g
    exact l.not_ge (E.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))
  refine ⟨j,face F.apex_plane ?_ (F.sample_plane j) b ?_ ?_ r (rim F z h j)⟩
  · rw [← preceding]; exact node_plane _ _
  · rw [swap,neg_pos]
    exact F.behind j
  suffices step : ∀ l : Fin (m+1), (∀ k, k < l → 0 < area F.side F.apex (F.sample k) P) →
      0 ≤ area F.side F.apex (F.before l) P from step j t
  intro l
  induction l using Fin.cases with
  | zero => rw [F.before_zero]; exact fun _ => first F z h
  | succ i => rw [F.before_succ]; exact fun k => (k _ i.castSucc_lt_succ).le

#print axioms contains

end Clip
end TriangleTree.FanSample
