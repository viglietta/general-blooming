import SolverContactRadiusLimit
import SolverContactRadiusPolynomial
import SolverPieces

namespace FiniteDrawing.FiniteZero.ContactRadius
open Set Filter Topology
noncomputable section

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {A : Set X} {B : Set Y} {h : X → ℝ} {k : Y → ℝ}
    {a : X → Z} {b : Y → Z} {r s R S δ : ℝ}

def ClosePair (A : Set X) (B : Set Y) (h : X → ℝ) (k : Y → ℝ)
    (a : X → Z) (b : Y → Z) (R S δ : ℝ) : Prop :=
  ∃ x ∈ cut A h R, ∃ y ∈ cut B k S, score a b (x,y) < δ

structure Certificate (A : Set X) (B : Set Y) (h : X → ℝ) (k : Y → ℝ)
    (a : X → Z) (b : Y → Z) (R S δ : ℝ) : Prop where
  verify : ∃ n N D i j Q, Cuts n N D i j Q R S δ ∧
    ∀ t ≥ R, ∀ u ≥ S, equation n N D Q t u (bounded A B h k a b t u) = 0

theorem projected_contact (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b)
    (hr : r ≤ R) (hs : s ≤ S) (test : Certificate A B h k a b R S δ) :
    (∃ z ∈ a '' A, z ∈ closure (b '' B)) ↔ ClosePair A B h k a b R S δ := by
  obtain ⟨n,N,D,i,j,Q,cuts,law⟩ := test.verify
  let f := limitCost A B h a b
  let g := bounded A B h k a b
  have T := J.product (H.compact R hr) (H.nonempty hr)
  have cf : ContinuousOn f (Ici R) :=
    (H.cost_continuous (residual_continuous ca b B)).mono (Ici_subset_Ici.mpr hr)
  have cg : ContinuousOn (g R) (Ici S) :=
    (T.cost_continuous (score_continuous ca cb)).mono (Ici_subset_Ici.mpr hs)
  have equiv := cuts.finite_test cf cg (fun _ ht => limit_nonneg H ca (hr.trans ht))
    (limit_le H J ca cb hr hs) (fun _ ht => bounded_tendsto H J ca cb (hr.trans ht)) law
  refine Iff.trans ?_ (equiv.trans (bounded_lt_iff H J ca cb hr hs δ))
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hit⟩
    exact ⟨max R (h x),le_max_left _ _,
      (limit_zero_iff H J.base_nonempty ca (hr.trans (le_max_left _ _))).mpr
        ⟨x,⟨hx,show h x ≤ max R (h x) from le_max_right _ _⟩,hit⟩⟩
  · rintro ⟨t,ht,z⟩
    obtain ⟨x,hx,hit⟩ := (limit_zero_iff H J.base_nonempty ca (hr.trans ht)).mp z
    exact ⟨a x,⟨x,hx.1,rfl⟩,hit⟩

theorem projected_incident {R' S' δ' : ℝ} (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b)
    (hr : r ≤ R) (hs : s ≤ S) (hr' : s ≤ R') (hs' : r ≤ S')
    (left : Certificate A B h k a b R S δ)
    (right : Certificate B A k h b a R' S' δ') :
    Signs.incident (a '' A) (b '' B) ↔
      ClosePair B A k h b a R' S' δ' ∨ ClosePair A B h k a b R S δ :=
  or_congr (projected_contact J H cb ca hr' hs' right)
    (projected_contact H J ca cb hr hs left)

#print axioms projected_contact
#print axioms projected_incident
end
end FiniteDrawing.FiniteZero.ContactRadius
