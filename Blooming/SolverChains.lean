import SolverCover
import Mathlib.Topology.MetricSpace.Thickening

namespace FiniteDrawing.FiniteZero
open Set SingleCut

variable {X : Type} [MetricSpace X] {K U : Set X} {x y : X}

def Steps (K : Set X) (r : ℝ) (x y : X) : Prop :=
  x ∈ K ∧ y ∈ K ∧ Reach (fun a b => a ∈ K ∧ b ∈ K ∧ Dist.dist a b < r) x y

theorem steps_of_preconnected {C : Set X} (hc : IsPreconnected C) (hs : C ⊆ K)
    (hx : x ∈ C) (hy : y ∈ C) (r : ℝ) (hr : 0 < r) : Steps K r x y := by
  let E (a b : X) := a ∈ K ∧ b ∈ K ∧ Dist.dist a b < r
  let A := {z | z ∈ K ∧ Reach E x z}
  have cover : C ⊆ closure A ∪ closure (K \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl (subset_closure h)
    · exact Or.inr (subset_closure ⟨hs hz,h⟩)
  refine ⟨hs hx,hs hy,?_⟩
  by_contra no
  have ax : x ∈ A := ⟨hs hx,.refl _⟩
  have outside : y ∈ K \ A := ⟨hs hy,fun h => no h.2⟩
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure
    isClosed_closure cover ⟨x,hx,subset_closure ax⟩ ⟨y,hy,subset_closure outside⟩
  obtain ⟨a,⟨ak,ar⟩,da⟩ := Metric.mem_closure_iff.mp ha r hr
  obtain ⟨b,⟨bk,br⟩,db⟩ := Metric.mem_closure_iff.mp hb r hr
  have az : E a z := ⟨ak,hs hz,by rwa [dist_comm]⟩
  have zb : E z b := ⟨hs hz,bk,db⟩
  exact br ⟨bk,ar.trans (.step az (.single zb))⟩

theorem steps_of_joined (h : JoinedIn K x y) (r : ℝ) (hr : 0 < r) :
    Steps K r x y :=
  steps_of_preconnected (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
    pathComponentIn_subset (mem_pathComponentIn_self h.source_mem) h r hr

theorem Steps.invariant {r : ℝ} (s : Steps K r x y)
    (step : ∀ a ∈ K, ∀ b ∈ K, Dist.dist a b < r → a ∈ U → b ∈ U) :
    x ∈ U → y ∈ U := by
  have p := s.2.2
  clear s
  induction p with
  | refl => exact id
  | step e _ ih => exact fun h => ih (step _ e.1 _ e.2.1 e.2.2 h)

theorem steps_radius (comp : IsCompact K) (cu : IsClosed U) (cv : IsClosed (K \ U)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b : X, Steps K r a b → a ∈ U → b ∈ U := by
  have kc := comp.of_isClosed_subset cv sdiff_subset
  obtain ⟨r,hr,sub⟩ := kc.exists_thickening_subset_open cu.isOpen_compl
    (fun _ h => h.2)
  refine ⟨r,hr,fun _ _ s => s.invariant ?_⟩
  intro a _ b hb d ha
  by_contra no
  exact sub (Metric.mem_thickening_iff.mpr ⟨b,⟨hb,no⟩,d⟩) ha

theorem steps_closed (comp : IsCompact K) (cu : IsClosed U) (cv : IsClosed (K \ U))
    (hx : x ∈ U) (h : ∀ r : ℝ, 0 < r → Steps K r x y) : y ∈ U := by
  obtain ⟨r,hr,kept⟩ := steps_radius comp cu cv
  exact kept _ _ (h r hr) hx

theorem component_iff_steps (comp : IsCompact K) :
    y ∈ connectedComponentIn K x ↔ ∀ r : ℝ, 0 < r → Steps K r x y := by
  constructor
  · intro h
    have hx : x ∈ K := by
      by_contra out
      simp [connectedComponentIn,out] at h
    exact steps_of_preconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx) h
  intro h
  have hx := (h 1 one_pos).1
  have hy := (h 1 one_pos).2.1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  rw [connectedComponentIn_eq_image hx,connectedComponent_eq_iInter_isClopen]
  refine ⟨⟨y,hy⟩,mem_iInter.mpr ?_,rfl⟩
  rintro ⟨U,cu,xu⟩
  have closed := comp.isClosed.isClosedMap_subtypeVal
  have cv := closed _ cu.compl.isClosed
  rw [image_compl_eq_range_sdiff_image Subtype.val_injective,Subtype.range_coe] at cv
  obtain ⟨z,hz,e⟩ := steps_closed comp (closed _ cu.isClosed) cv
    (show x ∈ Subtype.val '' U from ⟨⟨x,hx⟩,xu,rfl⟩) h
  exact (show z = ⟨y,hy⟩ from Subtype.ext e) ▸ hz

#print axioms steps_of_joined
#print axioms steps_closed
#print axioms component_iff_steps
end FiniteDrawing.FiniteZero
