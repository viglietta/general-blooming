import SolverFew
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace FiniteDrawing.FiniteZero
open Set

open scoped unitInterval

variable {X : Type} [MetricSpace X] {S C : Set X} {δ : ℝ} {x y : X}

def Mesh (S : Set X) (δ : ℝ) : Prop :=
  ∃ T : Set (Set X), T.Finite ∧
    (∀ U ∈ T, U ⊆ S ∧ IsClosed U ∧ IsPreconnected U ∧
      ∀ a ∈ U, ∀ b ∈ U, Dist.dist a b ≤ δ) ∧
    ∀ z ∈ S, ∃ U ∈ T, z ∈ U

def ShortArcs (X : Type) [MetricSpace X] : Prop :=
  ∀ a b : X, ∃ p : Path a b, ∀ t, Dist.dist (p t) a ≤ Dist.dist b a

theorem pi_arcs (ι : Type) [Fintype ι] : ShortArcs (ι → ℝ) := by
  intro a b
  refine ⟨Path.segment a b, fun t => (dist_pi_le_iff dist_nonneg).2 fun i => ?_⟩
  have hi := (dist_pi_le_iff dist_nonneg).1 (le_refl (Dist.dist b a)) i
  apply le_trans _ hi
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, Real.dist_eq, Real.dist_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (1 - (t : ℝ)) * a i + (t : ℝ) * b i - a i = (t : ℝ) * (b i - a i) by ring,
    abs_mul, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.property.2

theorem Mesh.propagate (m : Mesh S δ) (sub : C ⊆ S) (hC : IsPreconnected C)
    (hx : x ∈ C) (hy : y ∈ C) (R : X → Prop) (start : R x)
    (step : ∀ a ∈ C, R a → ∀ b ∈ C, ∀ U ⊆ S, IsPreconnected U →
      (∀ v ∈ U, ∀ w ∈ U, Dist.dist v w ≤ δ) → a ∈ U → b ∈ U → R b) : R y := by
  obtain ⟨T,hT,hU,cover⟩ := m
  let side (P : X → Prop) := {U ∈ T | ∃ a ∈ C, P a ∧ a ∈ U}
  have cl (P) : IsClosed (⋃₀ side P) :=
    (hT.subset (show side P ⊆ T from fun _ h => h.1)).isClosed_sUnion
      (fun U h => (hU U h.1).2.1)
  have put (P : X → Prop) {a} (ha : a ∈ C) (hp : P a) : a ∈ ⋃₀ side P := by
    obtain ⟨U,ht,hu⟩ := cover a (sub ha)
    exact ⟨U,⟨ht,a,ha,hp,hu⟩,hu⟩
  by_contra no
  let Q := fun z => ¬ R z
  have split : C ⊆ ⋃₀ side R ∪ ⋃₀ side Q := by
    intro z hz
    by_cases h : R z
    · exact Or.inl (put R hz h)
    · exact Or.inr (put Q hz h)
  obtain ⟨z,hz,⟨U,⟨hu,a,ha,ra,au⟩,zu⟩,⟨V,⟨hv,b,hb,nb,bv⟩,zv⟩⟩ :=
    isPreconnected_closed_iff.mp hC _ _ (cl R) (cl Q) split
      ⟨x,hx,put R hx start⟩ ⟨y,hy,put Q hy no⟩
  obtain ⟨su,_,cu,du⟩ := hU U hu
  obtain ⟨sv,_,cv,dv⟩ := hU V hv
  exact nb (step z hz (step a ha ra z hz U su cu du au zu) b hb V sv cv dv zv bv)

end FiniteDrawing.FiniteZero
