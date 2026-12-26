import SolverSampleFence

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {n N i : ℕ} (C : Balance.Chain n) (d : Side) (r : ℝ)

theorem foot_le (h : i ≤ n) :
    d.X (vertex C d r n) ≤ d.X (vertex C d r i) := by
  suffices u : C.place n ≤ C.place i by cases d <;> exact u
  rcases h.eq_or_lt with e|e
  · rw [e]
  obtain ⟨a,b⟩ := C.chord e le_rfl
  have l := mul_le_mul_of_nonneg_left (C.increasing e le_rfl).le (C.chord_bounds e le_rfl).1
  linarith only [a,b,l]

def stations : Set Pt := {z | ∃ j ≤ n, z = coords (vertex C d r j)}
def foot := coords (vertex C d r n)
def alongX (p : Pt) := d.X (SaddleKin.point p) - C.place n

theorem has_foot : foot C d r ∈ stations C d r := ⟨n,le_rfl,rfl⟩

theorem nearX {z : Pt} (h : z ∈ stations C d r) : 0 ≤ alongX C d z := by
  obtain ⟨j,t,rfl⟩ := h
  have u := foot_le C d r t
  cases d <;> exact sub_nonneg.mpr u

theorem affineX : LinearTest (alongX C d) := by
  intro a b e p q
  cases d <;> simp only [alongX,SaddleKin.point,Side.X,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith only [congrArg (· * C.place n) e]

variable {r} {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n)
    (D : Balance.Chain N) {d' : Side} (ne : d ≠ d')

include ne
theorem farX {z : Pt} (h : z ∈ stations D d' r) :
    alongX (G.track S (sign d)) d z < 0 := by
  obtain ⟨j,t,rfl⟩ := h
  have e : d.X (vertex D d' r j) = -reach r * D.time j := by
    cases d <;> cases d' <;> first | rfl | exact (ne rfl).elim
  have v := far_end G S (sign d) (long_chain (G.track S (sign d)))
  have p := reach_pos S.pos
  have l : 1 ≤ D.time j := by
    rcases (Nat.zero_le j).eq_or_lt with a|a
    · rw [← a,D.ends.1]
    exact D.ends.1.symm.le.trans (D.increasing a t).le
  change d.X (vertex D d' r j) - _ < 0
  rw [e]
  linarith only [(abs_le.mp v).1,(reach_large S.toSmall).2.1,p,
    mul_le_mul_of_nonneg_left l p.le]

variable {s t : Set Pt} {p : Pt}
theorem across (a : s ⊆ stations (G.track S (sign d)) d r)
    (b : t ⊆ insert (foot (G.track S (sign d)) d r) (stations D d' r))
    (u : p ∈ convexHull ℝ s) (v : p ∈ convexHull ℝ t) :
    p = foot (G.track S (sign d)) d r ∧ p ∈ t := by
  let B := G.track S (sign d)
  have L := nonneg (affineX B d) (fun z hz => nearX B d r (a hz)) u
  have R := constrained (negative (affineX B d)) (s:=t) (t:={foot B d r}) (by
    intro z hz
    rcases b hz with e|e
    · rw [e]
      have k : alongX B d (foot B d r) = 0 := by
        apply sub_eq_zero.mpr
        cases d <;> rfl
      exact ⟨neg_nonneg.mpr k.le,fun _ => rfl⟩
    have k := farX d G S D ne e
    exact ⟨neg_nonneg.mpr k.le,fun h => (k.ne (neg_eq_zero.mp h)).elim⟩) v
  have h := R.2 (neg_eq_zero.mpr (le_antisymm (neg_nonneg.mp R.1) L))
  have k : p ∈ convexHull ℝ ({foot B d r} : Set Pt) :=
    convexHull_mono Set.inter_subset_right h
  have eq : p = foot B d r := by simpa only [convexHull_singleton,Set.mem_singleton_iff] using k
  refine ⟨eq,?_⟩
  by_contra q
  have e : t ∩ {foot B d r} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨w,e⟩
    have k : z = p := (show z = foot B d r from e).trans eq.symm
    exact q (k ▸ w)
  rw [e,convexHull_empty] at h
  exact h

#print axioms foot_le
#print axioms across

end Deck
end TriangleTree.FanSample
