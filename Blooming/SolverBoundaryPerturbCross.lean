import SolverCoercive
import SolverAccum

namespace FiniteDrawing.FiniteZero.Boundary
open Filter Topology Set Metric
noncomputable section

theorem minimum_crossing {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {K : Set X} (comp : IsCompact K) {U : Set P} (conn : IsPreconnected U)
    (G : P → X → ℝ) (cg : Continuous (fun w : P × X => G w.1 w.2))
    (lo : ∃ a ∈ U, ∃ x ∈ K, G a x ≤ 0) (hi : ∃ b ∈ U, ∀ x ∈ K, 0 ≤ G b x) :
    ∃ t ∈ U, ∃ x ∈ K, G t x = 0 ∧ ∀ y ∈ K, 0 ≤ G t y := by
  let A := {t | ∃ x ∈ K, G t x ≤ 0}
  let B := {t | ∀ x ∈ K, 0 ≤ G t x}
  have clA : IsClosed A := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro t ht
    have pos : ∀ᶠ u in 𝓝 t, ∀ x ∈ K, 0 < G u x := by
      apply comp.eventually_forall_of_forall_eventually
      intro x hx
      apply (isOpen_lt continuous_const cg).mem_nhds
      exact lt_of_not_ge (fun e => ht ⟨x,hx,e⟩)
    exact pos.mono fun u hu ⟨x,hx,e⟩ => (hu x hx).not_ge e
  have clB : IsClosed B := by
    have eq : B = ⋂ x ∈ K, {u | 0 ≤ G u x} := by ext; simp [B]
    rw [eq]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const
      (cg.comp (continuous_id.prodMk continuous_const))
  have cover : U ⊆ A ∪ B := by
    intro t _
    by_cases h : t ∈ A
    · exact Or.inl h
    exact Or.inr fun y hy => le_of_not_gt (fun lt => h ⟨y,hy,lt.le⟩)
  obtain ⟨t,ht,⟨x,hx,hg⟩,high⟩ := isPreconnected_closed_iff.mp conn A B clA clB cover lo hi
  exact ⟨t,ht,x,hx,le_antisymm hg (high x hx),high⟩

variable {P ι : Type} [TopologicalSpace P] [Fintype ι]
    (F : P → (ι → ℝ) → ℝ) (d : ℕ)

def feasible := {t | ∃ x, F t x = 0}

def events (c : ℝ) : Set (P × ℝ) :=
  {w | 0 < w.2 ∧ ∃ x,
    F w.1 x + w.2 * penalty d x = c * w.2 ∧
    ∀ᶠ y in 𝓝 x, F w.1 x + w.2 * penalty d x ≤ F w.1 y + w.2 * penalty d y}

variable (cf : Continuous (fun w : P × (ι → ℝ) => F w.1 w.2))
    (pos : ∀ t x, 0 ≤ F t x)
include cf pos

theorem crossing {U : Set P} (conn : IsPreconnected U)
    {a b : P} (ha : a ∈ U) (hb : b ∈ U) {z : ι → ℝ} (zero : F a z = 0)
    (bad : b ∉ feasible F) {c : ℝ} (budget : penalty d z ≤ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t ∈ U, (t,ε) ∈ events F d c := by
  let K := {x : ι → ℝ | penalty d x ≤ c}
  have comp : IsCompact K := penalty_compact d c
  have high : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K, c*ε < F b y + ε*penalty d y := by
    apply comp.eventually_forall_of_forall_eventually
    intro y _
    have a : Continuous (fun v : ℝ × (ι → ℝ) => F b v.2) :=
      cf.comp (continuous_const.prodMk continuous_snd)
    have p := (penalty_cont (ι:=ι) d).comp (continuous_snd (X:=ℝ))
    apply (isOpen_lt (continuous_const.mul continuous_fst)
      (a.add (continuous_fst.mul p))).mem_nhds
    change c*0 < F b y + 0*penalty d y
    rw [mul_zero,zero_mul,add_zero]
    exact lt_of_le_of_ne (pos b y) (fun e => bad ⟨y,e.symm⟩)
  have above : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  filter_upwards [above,high.filter_mono nhdsWithin_le_nhds] with ε he hi
  let G (t : P) (x : ι → ℝ) := F t x + ε * penalty d x - c*ε
  have cg : Continuous (fun w : P × (ι → ℝ) => G w.1 w.2) :=
    (cf.add (continuous_const.mul ((penalty_cont d).comp continuous_snd))).sub continuous_const
  have low : G a z ≤ 0 := by
    unfold G
    rw [sub_nonpos,zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right budget he.le
  obtain ⟨t,ht,x,_,eq,least⟩ := minimum_crossing comp conn G cg ⟨a,ha,z,budget,low⟩
    ⟨b,hb,fun y hy => sub_nonneg.mpr (hi y hy).le⟩
  have ex : F t x + ε * penalty d x = c * ε := sub_eq_zero.mp eq
  refine ⟨t,ht,he,x,ex,Eventually.of_forall fun y => ?_⟩
  change F t x + ε * penalty d x ≤ F t y + ε * penalty d y
  rw [ex]
  by_cases ky : penalty d y ≤ c
  · exact sub_nonneg.mp (least y ky)
  rw [mul_comm c ε]
  exact (mul_le_mul_of_nonneg_left (le_of_not_ge ky) he.le).trans
    (le_add_of_nonneg_left (pos t y))

#print axioms crossing

end
end FiniteDrawing.FiniteZero.Boundary
