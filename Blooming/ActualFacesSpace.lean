import FaceMotion
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

noncomputable section
namespace SaddleShell.ActualFaces
open Set

def relativeInterior (S : Set Point) : Set Point :=
  (↑) '' interior ((↑) ⁻¹' S : Set (affineSpan ℝ S))

variable {S : Set Point} {P Q : Point}

theorem member (hp : P ∈ relativeInterior S) : P ∈ S := by
  obtain ⟨u,hu,rfl⟩ := hp
  exact (show u ∈ ((↑) ⁻¹' S : Set (affineSpan ℝ S)) from interior_subset hu)

theorem backward (hp : P ∈ relativeInterior S) : prolong S P := by
  intro Q hq
  obtain ⟨u,hu,rfl⟩ := hp
  let A := affineSpan ℝ S
  have hv : Q ∈ A := subset_affineSpan ℝ _ hq
  have hmix (s : ℝ) : mix3 u.val Q s ∈ A := by
    have e : mix3 u.val Q s = s • (Q -ᵥ u.val) +ᵥ u.val := by
      change mix3 u.val Q s = s • (Q - u.val) + u.val
      ext <;> simp [mix3] <;> ring
    rw [e]
    exact A.smul_vsub_vadd_mem s hv u.property u.property
  let f : ℝ → A := fun s => ⟨mix3 u.val Q s,hmix s⟩
  have h0 : f 0 = u := Subtype.ext (by simp [f,mix3])
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    unfold mix3
    fun_prop
  have h : f ⁻¹' ((↑) ⁻¹' S : Set A) ∈ nhds (0:ℝ) :=
    hc.continuousAt.preimage_mem_nhds (h0.symm ▸ mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨δ,hδ,e⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨-δ/2,by linarith,e ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

def Line (g : Point → ℝ) := ∀ P Q t, g (mix3 P Q t) = (1-t)*g P + t*g Q

theorem zero_span {g : Point → ℝ} (lin : Line g) (zero : ∀ R ∈ S, g R = 0)
    (hp : P ∈ affineSpan ℝ S) : g P = 0 := by
  let Z : AffineSubspace ℝ Point := {
    carrier := {R | g R = 0}
    smul_vsub_vadd_mem' := by
      intro s X Y W hx hy hw
      change g X = 0 at hx
      change g Y = 0 at hy
      change g W = 0 at hw
      change g (s • (X-Y) + W) = 0
      have he : s • (X-Y) + W = mix3 (mix3 W X (2*s)) (mix3 W Y (-2*s)) (1/2) := by
        ext <;> simp [mix3] <;> ring
      rw [he,lin,lin,lin,hx,hy,hw]
      ring }
  exact (show affineSpan ℝ S ≤ Z from affineSpan_le_of_subset_coe (fun R h => zero R h)) hp

variable {I : Type*} [Finite I] {g : I → Point → ℝ} {i : I}

def Strict (g : I → Point → ℝ) (i : I) (P : Point) := ∀ j, j ≠ i → 0 < g j P

theorem relative_iff (lin : ∀ j, Line (g j)) (hc : ∀ j, Continuous (g j))
    (descr : ∀ R, R ∈ S ↔ g i R = 0 ∧ ∀ j, 0 ≤ g j R)
    (witness : ∃ X ∈ S, Strict g i X) (hp : P ∈ S) :
    P ∈ relativeInterior S ↔ Strict g i P := by
  constructor
  · intro h j hj
    obtain ⟨X,hx,hk⟩ := witness
    obtain ⟨t,ht,he⟩ := backward h X hx
    have e := ((descr _).mp he).2 j
    rw [lin] at e
    apply lt_of_le_of_ne (((descr _).mp hp).2 j)
    intro heq
    rw [← heq,mul_zero,zero_add] at e
    exact (mul_neg_of_neg_of_pos ht (hk j hj)).not_ge e
  · intro h
    let A := affineSpan ℝ S
    let V : Set A := ⋂ j : {j // j ≠ i}, {R : A | 0 < g j R.val}
    have ho : IsOpen V := isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((hc j).comp continuous_subtypeVal)
    refine ⟨⟨P,subset_affineSpan ℝ _ hp⟩,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
    have hm : (⟨P,subset_affineSpan ℝ _ hp⟩ : A) ∈ V :=
      mem_iInter.mpr fun j => h j j.property
    apply Filter.mem_of_superset (ho.mem_nhds hm)
    intro R hr
    have hz : g i R.val = 0 := zero_span (lin i) (fun X hx => ((descr X).mp hx).1) R.property
    refine (descr R.val).mpr ⟨hz,fun j => ?_⟩
    by_cases he : j = i
    · rw [he,hz]
    exact le_of_lt (show 0 < g j R.val from mem_iInter.mp hr ⟨j,he⟩)

end SaddleShell.ActualFaces
