import SolverMinima

namespace FiniteDrawing.FiniteZero
open Set Filter Topology
variable {X : Type} [TopologicalSpace X] {K : Set X}

theorem accumulation (comp : IsCompact K) {M : Set (ℝ × X)}
    (hit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ K, (ε,z) ∈ M) :
    ∃ y ∈ K, ((0 : ℝ),y) ∈ closure M := by
  by_contra no
  have avoid : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, (ε,z) ∉ closure M := by
    apply comp.eventually_forall_of_forall_eventually
    intro z hz
    exact isClosed_closure.isOpen_compl.mem_nhds (fun e => no ⟨z,hz,e⟩)
  obtain ⟨ε,⟨z,hz,m⟩,e⟩ := (hit.and (avoid.filter_mono nhdsWithin_le_nhds)).exists
  exact e z hz (subset_closure m)

theorem accumulated_all (comp : IsCompact K) {F B : X → ℝ}
    (cf : Continuous F) (cb : Continuous B) (pos : ∀ z, 0 ≤ F z) (bp : ∀ z, 0 ≤ B z)
    {x : X} (hx : x ∈ K) (zx : F x = 0) :
    ∃ y ∈ K, F y = 0 ∧ (∀ z ∈ K, F z = 0 → B y ≤ B z) ∧
      (0,y) ∈ closure {p : ℝ × X | 0 < p.1 ∧ p.2 ∈ K ∧
        ∀ z ∈ K, F p.2 + p.1 * B p.2 ≤ F z + p.1 * B z} := by
  let M := {p : ℝ × X | 0 < p.1 ∧ p.2 ∈ K ∧
    ∀ z ∈ K, F p.2 + p.1 * B p.2 ≤ F z + p.1 * B z}
  have hit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ K, (ε,z) ∈ M := by
    have above : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    apply above.mono
    intro ε he
    have c : Continuous (fun z => F z + ε * B z) := cf.add (continuous_const.mul cb)
    obtain ⟨z,hz,least⟩ := comp.exists_isMinOn ⟨x,hx⟩ c.continuousOn
    exact ⟨z,hz,he,hz,fun _ h => least h⟩
  obtain ⟨y,hy,lim⟩ := accumulation comp hit
  have compare {p : ℝ × X} (m : p ∈ M) {z} (hz : z ∈ K) (eq : F z = 0) :
      F p.2 + p.1 * B p.2 ≤ p.1 * B z := by
    simpa only [eq,zero_add] using m.2.2 z hz
  refine ⟨y,hy,?_,?_,lim⟩
  · have sub : M ⊆ {p : ℝ × X | F p.2 ≤ p.1 * B x} := by
      intro p m
      exact (le_add_of_nonneg_right (mul_nonneg m.1.le (bp _))).trans (compare m hx zx)
    have closed := isClosed_le (cf.comp (continuous_snd (X:=ℝ)))
      (continuous_fst.mul (continuous_const (y:=B x)))
    have e : F y ≤ 0 * B x := closure_minimal sub closed lim
    rw [zero_mul] at e
    exact le_antisymm e (pos _)
  · intro z hz eq
    have sub : M ⊆ {p : ℝ × X | B p.2 ≤ B z} := by
      intro p m
      exact le_of_mul_le_mul_left ((le_add_of_nonneg_left (pos _)).trans (compare m hz eq)) m.1
    exact closure_minimal sub (isClosed_le (cb.comp continuous_snd) continuous_const) lim

theorem accumulated (comp : IsCompact K) {F B : X → ℝ}
    (cf : Continuous F) (cb : Continuous B) (pos : ∀ z, 0 ≤ F z) (bp : ∀ z, 0 ≤ B z)
    {x : X} (hx : x ∈ K) (zx : F x = 0) :
    ∃ y ∈ K, F y = 0 ∧ B y ≤ B x ∧
      (0,y) ∈ closure {p : ℝ × X | 0 < p.1 ∧ p.2 ∈ K ∧
        ∀ z ∈ K, F p.2 + p.1 * B p.2 ≤ F z + p.1 * B z} := by
  obtain ⟨y,hy,e,b,m⟩ := accumulated_all comp cf cb pos bp hx zx
  exact ⟨y,hy,e,b x hx zx,m⟩

#print axioms accumulation
#print axioms accumulated_all
#print axioms accumulated
end FiniteDrawing.FiniteZero
