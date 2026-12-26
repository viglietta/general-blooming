import SolverSweepGraph
import SolverFinite

namespace FiniteDrawing.FiniteZero.Sweep.Track
open Set SingleCut
noncomputable section

variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ}
    {J : Type} {f : J → Track K t} {I : Set ℝ} {a : ℝ}

def Samples (f : J → Track K t) (I : Set ℝ) (a : ℝ) : Prop :=
  ∀ z ∈ fiber K t a, ∃ j, (f j).levels = I ∧ z ∈ part K t (f j).σ a

def Sampled (f : J → Track K t) : Prop :=
  ∀ x ∈ K, ∃ I, t x ∈ I ∧ IsPreconnected I ∧ (Regular K t I ∨ I = {t x}) ∧
    ∃ a ∈ I, Samples f I a

theorem Samples.cover [Finite J] (samples : Samples f I a)
    (h : Regular K t I) (c : IsPreconnected I) (ha : a ∈ I) :
    ∀ x ∈ slab K t I, ∃ j, x ∈ (f j).piece := by
  let L := {j : J // (f j).levels = I}
  let g := fun i : L => (f i.val).σ
  have sec (i : L) : Section K t I (g i) := i.property ▸ (f i.val).inside
  have good : ∀ x ∈ fiber K t a, ∃ i : L, x ∈ part K t (g i) a := by
    intro x hx
    obtain ⟨j,eq,hit⟩ := samples x hx
    exact ⟨⟨j,eq⟩,hit⟩
  intro x hx
  obtain ⟨i,hit⟩ := h.finite_sections c sec ha good x hx
  refine ⟨i.val,subset_closure (show x ∈ (f i.val).core from ?_)⟩
  unfold core
  rw [i.property]
  exact hit

theorem Sampled.cover [Finite J] (samples : Sampled f) : ∀ x ∈ K, ∃ j, x ∈ (f j).piece := by
  intro x hx
  obtain ⟨I,hI,c,r,a,ha,h⟩ := samples x hx
  rcases r with reg|eq
  · exact h.cover reg c ha x ⟨hx,hI⟩
  · have atx : a = t x := by rwa [eq,mem_singleton_iff] at ha
    subst a
    obtain ⟨j,ej,p⟩ := h x ⟨hx,rfl⟩
    refine ⟨j,subset_closure (show x ∈ (f j).core from ?_)⟩
    exact part_sat (ej.symm ▸ hI) p

variable {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ} {u : (ι → ℝ) → ℝ}
    {g : J → Track {x | P x = 0} u}

theorem polynomial_graph [Finite J] (hp : Degree d P)
    (comp : IsCompact {x | P x = 0}) (cont : ContinuousOn u {x | P x = 0})
    (align : ∀ i j, Aligned (g i) (g j)) (cover : Sampled g)
    {i j : J} {x y : ι → ℝ} (hx : x ∈ (g i).piece) (hy : y ∈ (g j).piece) :
    JoinedIn {z | P z = 0} x y ↔ Reach (fun a b => Meet (g a) (g b)) i j := by
  rw [← graph comp cont align cover.cover hx hy]
  have mem := (g i).piece_sub comp hx
  rw [connectedComponentIn_eq_image mem]
  constructor
  · intro p
    exact ⟨_,pathComponent_subset_component _ p.joined_subtype,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact compact_join hp comp _ _ hz

end
#print axioms polynomial_graph
end FiniteDrawing.FiniteZero.Sweep.Track
