import SolverContactRadiusShell

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open FiniteDrawing.FiniteZero.Sweep (Regular Section fiber sat)
open Bridge.Emit (ones)
noncomputable section

variable {n : ℕ} {P : Term} {x y : Fin n → ℝ} {a b r u : ℝ}

def level (n : ℕ) (P : Term) (b : ℝ) :=
  fiber (locus (n+1) (extra n P)) (penalty 0) b

theorem section_up (h : x ∈ cut (locus n P) (penalty 0) r) (u : ℝ) :
    Section (cut (locus (n+1) (extra n P)) (penalty 0) u)
      (penalty 0) (Ioo r u) (up x) := by
  refine ⟨(up_cont _).continuousOn,fun a ha => ?_⟩
  rw [cap_fiber ha.2.le]
  exact up_mem h.1 (le_trans h.2 ha.1.le)

theorem transfer (good : Safe (n+1) (extra n P) r)
    (hx : x ∈ cut (locus n P) (penalty 0) r)
    (hy : y ∈ cut (locus n P) (penalty 0) r) (ha : r < a) (hb : r < b)
    (same : up y a ∈ connectedComponentIn (level n P a) (up x a)) :
    up y b ∈ connectedComponentIn (level n P b) (up x b) := by
  let u := max a b + 1
  have au : a ∈ Ioo r u := ⟨ha,lt_of_le_of_lt (le_max_left a b) (lt_add_one _)⟩
  have bu : b ∈ Ioo r u := ⟨hb,lt_of_le_of_lt (le_max_right a b) (lt_add_one _)⟩
  have conn : IsConnected (Ioo r u) := ⟨⟨_,au⟩,isPreconnected_Ioo⟩
  have sx := section_up hx u
  have sy := section_up hy u
  let K := cut (locus (n+1) (extra n P)) (penalty 0) u
  have hit : up y a ∈ sat K (penalty 0) (Ioo r u) (up x) := by
    apply Sweep.part_sat au
    rw [Sweep.part,cap_fiber au.2.le]
    exact same
  have eq := ((good u).component conn sx hit).symm.trans
    ((good u).component conn sy (sy.self au))
  have mem := sy.self bu
  rw [← eq] at mem
  have t := mem.2
  rw [(sy.mem _ bu).2,Sweep.part,cap_fiber bu.2.le] at t
  exact t

theorem from_path (p : JoinedIn (locus n P) x y) (r : ℝ) :
    ∃ a > r, up y a ∈ connectedComponentIn (level n P a) (up x a) := by
  obtain ⟨q,hq⟩ := p
  obtain ⟨B,hB⟩ := (isCompact_range ((penalty_cont 0).comp q.continuous)).bddAbove
  let a := max B r + 1
  have ha : r < a := lt_of_le_of_lt (le_max_right B r) (lt_add_one _)
  have hB' : B ≤ a := le_trans (le_max_left B r) (lt_add_one _).le
  have base : JoinedIn (cut (locus n P) (penalty 0) a) x y :=
    ⟨q,fun t => ⟨hq t,show penalty 0 (q t) ≤ a from (hB (mem_range_self t)).trans hB'⟩⟩
  have lifted : JoinedIn (level n P a) (up x a) (up y a) := by
    apply (base.map (at_cont a).continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact up_mem hz.1 hz.2
  exact ⟨a,ha,(isPathConnected_pathComponentIn lifted.source_mem).isConnected.isPreconnected
    |>.subset_connectedComponentIn (mem_pathComponentIn_self lifted.source_mem)
      pathComponentIn_subset lifted⟩

theorem to_path (h : up y b ∈ connectedComponentIn (level n P b) (up x b))
    (hx : x ∈ cut (locus n P) (penalty 0) b) : JoinedIn (locus n P) x y := by
  have init : up x b ∈ level n P b := up_mem hx.1 hx.2
  have conn : IsPreconnected (connectedComponentIn (level n P b) (up x b)) :=
    isPreconnected_connectedComponentIn
  have sub : drop '' connectedComponentIn (level n P b) (up x b) ⊆ locus n P := by
    rintro _ ⟨z,hz,rfl⟩
    exact (drop_mem (connectedComponentIn_subset _ _ hz)).1
  have src := mem_image_of_mem drop (mem_connectedComponentIn init)
  have dst := mem_image_of_mem drop h
  rw [drop_up] at src dst
  have ok := (conn.image drop drop_cont.continuousOn).subset_connectedComponentIn src sub dst
  rw [connectedComponentIn_eq_image hx.1] at ok
  obtain ⟨z,hz,rfl⟩ := ok
  exact (zero_join (SectionTerms.degree n P) ⟨x,hx.1⟩ z).mp hz

theorem truncate (good : Safe (n+1) (extra n P) r)
    (hx : x ∈ cut (locus n P) (penalty 0) r)
    (hy : y ∈ cut (locus n P) (penalty 0) r) (hb : r < b) :
    JoinedIn (locus n P) x y ↔
      up y b ∈ connectedComponentIn (level n P b) (up x b) := by
  constructor
  · intro h
    obtain ⟨a,ha,p⟩ := from_path h r
    exact transfer good hx hy ha hb p
  · intro h
    exact to_path h ⟨hx.1,show penalty 0 x ≤ b from le_trans hx.2 hb.le⟩

#print axioms truncate
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
