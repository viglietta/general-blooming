import CornerJoin
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace FiniteDrawing.Separation
open SaddleShell Set
variable {A : Set Point} {p q x : Point}

def eval (c : Point) (b : ℝ) (p : Point) : ℝ :=
  c.1*p.1 + c.2.1*p.2.1 + c.2.2*p.2.2 + b

theorem convex_sign (c : Point) (b : ℝ) : Convex ℝ {p | 0 ≤ eval c b p} := by
  intro u hu v hv a d ha hd hs
  change 0 ≤ eval c b (a • u + d • v)
  have he : eval c b (a • u + d • v) = a * eval c b u + d * eval c b v := by
    simp only [eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -b*hs
  rw [he]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hd hv)

private theorem nonneg (p q : Point) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

private theorem derivative_sign {w L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ t*(2*w + t*L)) : 0 ≤ w := by
  by_contra! hw
  let t := -w / (L-w)
  have d : 0 < L-w := sub_pos.mpr (hw.trans_le hL)
  have ht : 0 < t := div_pos (neg_pos.mpr hw) d
  have he : t ≤ 1 := (div_le_one d).mpr (by linarith)
  have eq : t*(L-w) = -w := div_mul_cancel₀ _ d.ne'
  have neg : 2*w+t*L < 0 := by linarith [mul_neg_of_pos_of_neg ht hw]
  exact (mul_neg_of_pos_of_neg ht neg).not_ge (h t ⟨ht.le,he⟩)

theorem nearest (cv : Convex ℝ A) (hq : q ∈ A) (least : IsMinOn (sqDist p) A q)
    (hx : x ∈ A) : 0 ≤ eval (q-p) (-eval (q-p) 0 q) x := by
  apply derivative_sign (nonneg q x)
  intro t ht
  have h := least (cv hq hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  change sqDist p q ≤ sqDist p ((1-t) • q + t • x) at h
  rw [variance q x p (sub_add_cancel 1 t)] at h
  simp only [eval,sqDist,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linarith

theorem separate (hA : A.Finite) (hp : p ∉ convexHull ℝ A) :
    ∃ c : Point, ∃ b : ℝ, (∀ x ∈ A, 0 ≤ eval c b x) ∧ eval c b p < 0 := by
  by_cases ne : A.Nonempty
  · have hc : Continuous (sqDist p) := by unfold sqDist; fun_prop
    obtain ⟨q,hq,least⟩ := (hA.isCompact_convexHull ℝ).exists_isMinOn
      (ne.mono (subset_convexHull ℝ A)) hc.continuousOn
    refine ⟨q-p,-eval (q-p) 0 q,fun x hx =>
      nearest (convex_convexHull ℝ A) hq least (subset_convexHull ℝ A hx),?_⟩
    have pos : 0 < sqDist p q := lt_of_le_of_ne (nonneg _ _) (by
      intro eq
      exact hp ((equal eq.symm).symm ▸ hq))
    simp only [eval,sqDist,Prod.fst_sub,Prod.snd_sub] at pos ⊢
    linarith
  exact ⟨0,-1,fun x hx => (ne ⟨x,hx⟩).elim,by simp [eval]⟩

theorem mem_iff (hA : A.Finite) (p : Point) :
    p ∈ convexHull ℝ A ↔
      ∀ c : Point, ∀ b : ℝ, (∀ x ∈ A, 0 ≤ eval c b x) → 0 ≤ eval c b p := by
  constructor
  · intro hp c b h
    exact convexHull_min (fun x hx => h x hx) (convex_sign c b) hp
  intro h
  by_contra hp
  obtain ⟨c,b,hx,hb⟩ := separate hA hp
  exact hb.not_ge (h c b hx)

theorem polygon_iff {F : Type} (D : Data F) (d : F) (p : Point) :
    p ∈ polygon D d ↔
      ∀ c : Point, ∀ b : ℝ, (∀ v ∈ D d, 0 ≤ eval c b v.1) → 0 ≤ eval c b p := by
  rw [polygon,mem_iff ((D d).finite_toSet.image Prod.fst)]
  simp only [forall_mem_image,Finset.mem_coe]

#print axioms mem_iff
#print axioms polygon_iff
end FiniteDrawing.Separation
