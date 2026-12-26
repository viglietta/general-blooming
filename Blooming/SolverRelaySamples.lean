import SolverRelayFace

namespace Bridge.Workspace.Relay
open FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus)
open Triangular.BoxCut
open Param.Address
noncomputable section

variable {X : Type} {D : Data X} (a : Live D)

theorem next_face {v : ℝ} {x : SpaceAt a} (hx : x ∈ fiber (region a.val) (height a) v) :
    fiber (region a.val) (height a) v =
      face (surface a.val.query) (show a.val.k+1 ≤ D.n a.val.x from Task.lt a.property)
        (projectTo (show a.val.k+1 ≤ D.n a.val.x from Task.lt a.property) x) := by
  refine Subset.antisymm (next_subset a hx) ?_
  intro y hy
  refine ⟨⟨hy.1,Eq.trans ?_ hx.1.2⟩,Eq.trans ?_ hx.2⟩
  · funext i
    exact congrFun hy.2 ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
  · exact congrFun hy.2 ⟨a.val.k,Nat.lt_succ_self _⟩

theorem joined_component {Y : Type} [TopologicalSpace Y] {K : Set Y} {y p : Y}
    (e : JoinedIn K y p) : p ∈ connectedComponentIn K y := by
  rw [connectedComponentIn_eq_image e.source_mem]
  exact ⟨_,pathComponent_subset_component _ e.joined_subtype,rfl⟩

theorem samples : Coarse.CutSamples (region a.val) (height a) := by
  intro v
  by_cases has : (fiber (region a.val) (height a) v).Nonempty
  · obtain ⟨x,hx⟩ := has
    let n := D.n a.val.x
    let P := D.P a.val.x
    have le : a.val.k+1 ≤ n := Task.lt a.property
    let z := projectTo le x
    have eq : fiber (region a.val) (height a) v = domain n (pinned n P (a.val.k+1)) z :=
      (next_face a hx).trans (pinned_domain P le z).symm
    rw [eq]
    obtain ⟨S,fin,_,sub,hit⟩ := improved_bound (run_degree n (pinned n P (a.val.k+1)) z)
    refine ⟨S,fin,sub,?_⟩
    intro p hp
    obtain ⟨y,hy,e⟩ := hit p hp
    exact ⟨y,hy,joined_component e⟩
  · exact ⟨∅,finite_empty,empty_subset _,fun y hy => (has ⟨y,hy⟩).elim⟩

theorem compact : IsCompact (region a.val) :=
  compact_face (D.compact a.val.x) _ _

#print axioms samples
end
end Bridge.Workspace.Relay
