import SolverContactRadiusTest

namespace FiniteDrawing.FiniteZero.ContactRadius
open Set Filter Topology
noncomputable section

variable {m : ℕ}

def Fits (x y : Fin m → ℝ) (v : ℝ) (z : Fin m → ℝ) (w : ℝ) :=
  v = w^2 ∧ ∀ i, v = (x i - y i)^2 + (z i)^2

theorem fits_iff (x y : Fin m → ℝ) (v : ℝ) :
    (∃ z w, Fits x y v z w) ↔ Dist.dist x y ^ 2 ≤ v := by
  constructor
  · rintro ⟨z,w,rfl,each⟩
    rw [← sq_abs w,sq_le_sq₀ dist_nonneg (abs_nonneg _),dist_pi_le_iff (abs_nonneg _)]
    intro i
    rw [Real.dist_eq,← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs,each i]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro le
    have hv : 0 ≤ v := (sq_nonneg _).trans le
    let z (i : Fin m) := Real.sqrt (v-(x i-y i)^2)
    refine ⟨z,Real.sqrt v,(Real.sq_sqrt hv).symm,fun i => ?_⟩
    have small := (dist_pi_le_iff dist_nonneg).mp (le_refl (Dist.dist x y)) i
    have bound : (x i - y i)^2 ≤ v := by
      apply le_trans _ le
      rw [← sq_abs (x i - y i)]
      exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr (by rwa [Real.dist_eq] at small)
    unfold z
    rw [Real.sq_sqrt (sub_nonneg.mpr bound)]
    ring

variable {X Y W : Type} [MetricSpace X] [MetricSpace Y] [TopologicalSpace W]
    {A K : Set X} {B L : Set Y} {T : Set W} {f : W → X} {g : W → Y} {v : W → ℝ}
    {h : X → ℝ} {k : Y → ℝ} {r s t u : ℝ}
    {a : X → Fin m → ℝ} {b : Y → Fin m → ℝ}

def Presents (K : Set X) (L : Set Y) (h : X → ℝ) (k : Y → ℝ)
    (a : X → Fin m → ℝ) (b : Y → Fin m → ℝ) (t u : ℝ)
    (T : Set W) (f : W → X) (g : W → Y) (v : W → ℝ) :=
  ∀ x y d, (∃ z ∈ T, f z = x ∧ g z = y ∧ v z = d) ↔
    x ∈ cut K h t ∧ y ∈ cut L k u ∧ ∃ z w, Fits (a x) (b y) d z w

theorem local_cost (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b) (ht : r ≤ t) (hu : s ≤ u)
    (left : ∃ U, IsOpen U ∧ A = K ∩ U)
    (right : ∃ V, IsOpen V ∧ B = L ∩ V)
    (cf : Continuous f) (cg : Continuous g)
    (present : Presents K L h k a b t u T f g v) :
    ∃ p ∈ T, v p = bounded A B h k a b t u ∧ ∀ᶠ z in 𝓝[T] p, v p ≤ v z := by
  obtain ⟨U,opU,rfl⟩ := left
  obtain ⟨V,opV,rfl⟩ := right
  have P := J.product (H.compact t ht) (H.nonempty ht)
  obtain ⟨⟨x,y⟩,⟨⟨⟨⟨hx,hU⟩,smallX⟩,⟨hy,hV⟩⟩,smallY⟩,eq,least⟩ :=
    P.attained (score_continuous ca cb) hu

  obtain ⟨p,hp,fp,gp,vp⟩ :=
    (present x y (score a b (x,y))).mpr
      ⟨⟨hx,smallX⟩,⟨hy,smallY⟩,(fits_iff _ _ _).mpr (le_refl _)⟩
  refine ⟨p,hp,vp.trans eq,?_⟩
  have region := (opU.preimage cf).inter (opV.preimage cg)
  have inside : p ∈ f ⁻¹' U ∩ g ⁻¹' V := by
    simp only [mem_inter_iff,mem_preimage,fp,gp]
    exact ⟨hU,hV⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (region.mem_nhds inside)] with z hz near
  obtain ⟨first,second,slack⟩ :=
    (present (f z) (g z) (v z)).mp ⟨z,hz,rfl,rfl,rfl⟩
  rw [vp]
  exact (least (f z,g z) ⟨⟨⟨⟨first.1,near.1⟩,first.2⟩,⟨second.1,near.2⟩⟩,second.2⟩).trans
    ((fits_iff _ _ _).mp slack)

#print axioms fits_iff
#print axioms local_cost
end
end FiniteDrawing.FiniteZero.ContactRadius
