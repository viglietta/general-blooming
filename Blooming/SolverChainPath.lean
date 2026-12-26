import SolverCover
import Mathlib.Topology.Instances.Real.Lemmas

namespace FiniteDrawing.Signs
open Set Filter Topology

variable {X : Type} [MetricSpace X] {s : Set X} {z : X} {x : ℕ → X} {r : ℕ → ℝ}
namespace ChainPath
variable (a : ℕ → ℝ) (h : ∀ i, JoinedIn (s ∩ Metric.closedBall z (r i)) (x i) (x (i+1)))

noncomputable def segment (i : ℕ) (t : ℝ) : X :=
  (h i).somePath.extend ((t-a i)/(a (i+1)-a i))

theorem segment_mem (i : ℕ) (t : ℝ) :
    segment a h i t ∈ s ∩ Metric.closedBall z (r i) :=
  (h i).somePath_mem (projIcc 0 1 zero_le_one ((t-a i)/(a (i+1)-a i)))

noncomputable def part : ℕ → ℝ → X
  | 0, _ => x 0
  | i+1, t => if t ≤ a i then part i t else segment a h i t

theorem part_mem (m : ℕ) (t : ℝ) : part a h m t ∈ s := by
  induction m with
  | zero => exact (h 0).source_mem.1
  | succ m ih =>
    rw [part]
    split
    · exact ih
    · exact (segment_mem a h m t).1

theorem part_end (ha : StrictMono a) (m : ℕ) : part a h m (a m) = x m := by
  cases m with
  | zero => rfl
  | succ i =>
    have e := ha (Nat.lt_succ_self i)
    rw [part,ite_eq_right (not_le.mpr e),segment,div_self (sub_ne_zero.mpr e.ne'),Path.extend_one]

theorem part_continuous (ha : StrictMono a) (m : ℕ) : Continuous (part a h m) := by
  induction m with
  | zero => exact continuous_const
  | succ i ih =>
    have c : Continuous (segment a h i) := (h i).somePath.continuous_extend.comp
      ((continuous_id.sub continuous_const).div_const _)
    change Continuous (fun t => if t ≤ a i then part a h i t else segment a h i t)
    refine continuous_if_le continuous_id continuous_const ih.continuousOn c.continuousOn ?_
    intro t e
    change t = a i at e
    rw [e,part_end a h ha,segment,sub_self,zero_div,Path.extend_zero]

theorem stable (ha : StrictMono a) {i j : ℕ} (ij : i ≤ j) {t : ℝ} (u : t ≤ a i) :
    part a h j t = part a h i t := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j ij ih => rw [part,ite_eq_left (u.trans (ha.monotone ij)),ih]

theorem small (ha : StrictMono a) {i : ℕ} {t ε : ℝ}
    (u : a i < t) (v : ∀ j ≥ i, r j < ε) (m : ℕ) (b : t ≤ a m) :
    Dist.dist (part a h m t) z < ε := by
  induction m with
  | zero => exact False.elim ((not_le.mpr u) (b.trans (ha.monotone (Nat.zero_le _))))
  | succ j ih =>
    rw [part]
    split
    next e => exact ih e
    next =>
      have ij : i ≤ j := Nat.le_of_lt_succ (ha.lt_iff_lt.mp (u.trans_le b))
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp (segment_mem a h j t).2) (v j ij)

noncomputable def join (t : ℝ) : X := by
  classical
  exact if e : ∃ i, t ≤ a i then part a h e.choose t else z

theorem join_eq (ha : StrictMono a) {t : ℝ} {i : ℕ} (u : t ≤ a i) :
    join a h t = part a h i t := by
  have e : ∃ j, t ≤ a j := ⟨i,u⟩
  rw [join,dite_eq_left e]
  rcases le_total i e.choose with b | b
  · exact stable a h ha b u
  · exact (stable a h ha b e.choose_spec).symm

theorem join_mem (hz : z ∈ s) (t : ℝ) : join a h t ∈ s := by
  rw [join]
  split
  · exact part_mem a h _ _
  · exact hz

theorem join_continuous (ha : StrictMono a) (ub : ∀ i, a i < 1)
    (lim : Tendsto a atTop (𝓝 1)) (hr : Tendsto r atTop (𝓝 0)) :
    Continuous (join a h) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_or_ge t 1 with lo|hi
  · obtain ⟨i,u⟩ := (lim.eventually (lt_mem_nhds lo)).exists
    apply (part_continuous a h ha i).continuousAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds u] with y hy
    exact join_eq a h ha hy.le
  · have e : join a h t = z := by
      rw [join,dite_eq_right]
      rintro ⟨i,b⟩
      exact (ub i).not_ge (hi.trans b)
    rw [Metric.continuousAt_iff',e]
    intro ε pos
    obtain ⟨i,v⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds pos))
    filter_upwards [lt_mem_nhds ((ub i).trans_le hi)] with y hy
    rw [join]
    split
    next e => exact small a h ha hy v e.choose e.choose_spec
    next => rwa [dist_self]

end ChainPath

theorem chain_path (hz : z ∈ s) (x : ℕ → X) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, JoinedIn (s ∩ Metric.closedBall z (r i)) (x i) (x (i+1))) :
    JoinedIn s (x 0) z := by
  obtain ⟨a,ha,e,lim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by exact zero_lt_one)
  have c := ChainPath.join_continuous a h ha (fun i => (e i).2) lim hr
  refine JoinedIn.ofLine c.continuousOn ?_ ?_ ?_
  · exact ChainPath.join_eq a h ha (e 0).1.le
  · rw [ChainPath.join,dite_eq_right]
    rintro ⟨i,b⟩
    exact (e i).2.not_ge b
  · rintro _ ⟨t,_,rfl⟩
    exact ChainPath.join_mem a h hz t

#print axioms chain_path
end FiniteDrawing.Signs
