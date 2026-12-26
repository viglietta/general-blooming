import SolverDeformMass

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

def weights (K : Set (Set α)) : Set (α → ℝ) := {u | Allowed K u ∧ total u = 1}

def tests (K : Set (Set α)) : Set ((α → ℝ) × (α → ℝ)) :=
  (weights K ×ˢ weights K) ∩ {z | Apart z.1 z.2}

theorem supports_closed (K : Set (Set α)) :
    IsClosed {u : α → ℝ | ∃ s ∈ K, ∀ i ∉ s, u i = 0} := by
  have e : {u : α → ℝ | ∃ s ∈ K, ∀ i ∉ s, u i = 0} =
      ⋃ s ∈ K, ⋂ i ∉ s, {u : α → ℝ | u i = 0} := by ext; simp
  rw [e]
  exact (Set.toFinite K).isClosed_biUnion (fun s _ => isClosed_iInter (fun i =>
    isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const)))

theorem compact_weights (K : Set (Set α)) : IsCompact (weights K) := by
  have e : weights K = Icc (0 : α → ℝ) (fun _ => 1) ∩
      ({u : α → ℝ | ∃ s ∈ K, ∀ i ∉ s, u i = 0} ∩ {u | total u = 1}) := by
    ext u
    constructor
    · rintro ⟨h,w⟩
      refine ⟨⟨h.pos,fun i => ?_⟩,h.localize,w⟩
      exact (Finset.single_le_sum (f:=u) (fun j _ => h.pos j) (Finset.mem_univ i)).trans w.le
    rintro ⟨⟨h,_⟩,y,t⟩
    exact ⟨⟨h,y⟩,t⟩
  rw [e]
  exact isCompact_Icc.inter_right ((supports_closed K).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const))

theorem compact_tests (K : Set (Set α)) : IsCompact (tests K) := by
  have g := compact_weights K
  refine (g.prod g).inter_right ?_
  have e : {z : (α → ℝ) × (α → ℝ) | Apart z.1 z.2} =
      ⋂ i, ({z | z.1 i = 0} ∪ {z | z.2 i = 0}) := by ext; simp [Apart]
  rw [e]
  refine isClosed_iInter (fun i => IsClosed.union ?_ ?_)
  · exact isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const
  exact isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const

#print axioms compact_tests
end TriangleTree.Deform
