import SolverRefine
import SolverChainPath

namespace FiniteDrawing.Signs
open Set Filter Topology
variable {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
  {S : Set X} {p : X → Y} {z : Y} {a : X}

theorem access (hp : Continuous p)
    (small : ∀ r : ℝ, 0 < r → Few (sectionAt S p z r))
    (h : z ∈ closure (p '' pathComponentIn S a)) :
    JoinedIn (insert z (p '' pathComponentIn S a)) (p a) z := by
  obtain ⟨t,_,bt,lim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
  let r (i : ℕ) := 1 - t i
  have hr (i) : 0 < r i := sub_pos.mpr (bt i).2
  have l : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  obtain ⟨x,hx,j⟩ := shrinking_chain h pathComponentIn_subset r hr (fun i => small _ (hr i))
  have ha : a ∈ S := (hx 0).source_mem
  have c := isPathConnected_pathComponentIn ha
  have b := (isPathConnected_iff.mp c).2 _ (mem_pathComponentIn_self ha) _ (hx 0)
  have start : JoinedIn (insert z (p '' pathComponentIn S a)) (p a) (p (x 0)) :=
    (b.map hp.continuousOn).mono (subset_insert _ _)
  apply start.trans
  refine chain_path (mem_insert _ _) (fun i => p (x i)) r l (fun i => ?_)
  let U := sectionAt S p z (r i)
  have t := isPathConnected_pathComponentIn (j i).source_mem
  have step := (isPathConnected_iff.mp t).2 _ (mem_pathComponentIn_self (j i).source_mem) _ (j i)
  apply (step.map hp.continuousOn).mono
  rintro _ ⟨y,hy,rfl⟩
  have w : JoinedIn S (x i) y := (show JoinedIn U (x i) y from hy).mono inter_subset_left
  exact ⟨mem_insert_of_mem _ ⟨y,(hx i).trans w,rfl⟩,(pathComponentIn_subset hy).2⟩

#print axioms access
end FiniteDrawing.Signs
