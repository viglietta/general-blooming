import GateGeometry
import SepSpace

noncomputable section
namespace SurfaceExact.Polygon
open SaddleShell SaddleShell.Crease SaddleShell.ActualFaces FiniteDrawing
open ContinuousBlooming.Drawings.Integer.Gate
open scoped Classical
open Set Relation
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500


variable {S : Set Point} {a b c w : Point}

theorem between (ha : IsCorner S a) (hb : IsCorner S b) (ne : a ≠ b)
    (t : ℝ) (h : mix3 a b t ∈ S) : t ∈ UnitRange := by
  constructor
  · by_contra! z
    have k : 0 < 1-t := by linarith
    have u : 1/(1-t) ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one k).mpr (by linarith)⟩
    have e : mix3 b (mix3 a b t) (1/(1-t)) = a := by
      ext <;> simp only [mix3] <;> field_simp <;> ring
    exact ne (ha.2 b hb.1 _ h _ u e).1.symm
  · by_contra! z
    have k : 0 < t := by linarith
    have u : 1/t ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one k).mpr z⟩
    have e : mix3 a (mix3 a b t) (1/t) = b := by
      ext <;> simp only [mix3] <;> field_simp <;> ring
    exact ne (hb.2 a ha.1 _ h _ u e).1

theorem align {x y : Point} (n : x ≠ 0)
    (h : x.1*y.2.1-x.2.1*y.1 = 0) (k : x.1*y.2.2-x.2.2*y.1 = 0)
    (g : x.2.1*y.2.2-x.2.2*y.2.1 = 0) : ∃ t : ℝ, y = t • x := by
  by_cases a : x.1 = 0
  · by_cases b : x.2.1 = 0
    · have c : x.2.2 ≠ 0 := fun p => n (Prod.ext a (Prod.ext b p))
      refine ⟨y.2.2/x.2.2, ?_⟩
      ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
      · linear_combination -k
      · linear_combination -g
    refine ⟨y.2.1/x.2.1, ?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    · linear_combination -h
    · linear_combination g
  refine ⟨y.1/x.1, ?_⟩
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  · linear_combination h
  · linear_combination k

theorem split_plane {x y z : Point} (n : x ≠ 0) (f : ∀ t : ℝ, y ≠ t • x)
    (v : x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1)
      + x.2.2*(y.1*z.2.1-y.2.1*z.1) = 0) : ∃ u t : ℝ, z = u • x + t • y := by
  by_cases d0 : x.1*y.2.1-x.2.1*y.1 = 0
  swap
  · refine ⟨(z.1*y.2.1-z.2.1*y.1)/(x.1*y.2.1-x.2.1*y.1), (x.1*z.2.1-x.2.1*z.1)/(x.1*y.2.1-x.2.1*y.1), ?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff d0] <;>
      first | ring1 | linear_combination v
  by_cases d1 : x.1*y.2.2-x.2.2*y.1 = 0
  swap
  · refine ⟨(z.1*y.2.2-z.2.2*y.1)/(x.1*y.2.2-x.2.2*y.1), (x.1*z.2.2-x.2.2*z.1)/(x.1*y.2.2-x.2.2*y.1), ?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff d1] <;>
      first | ring1 | linear_combination -v
  by_cases d2 : x.2.1*y.2.2-x.2.2*y.2.1 = 0
  swap
  · refine ⟨(z.2.1*y.2.2-z.2.2*y.2.1)/(x.2.1*y.2.2-x.2.2*y.2.1), (x.2.1*z.2.2-x.2.2*z.2.1)/(x.2.1*y.2.2-x.2.2*y.2.1), ?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff d2] <;>
      first | ring1 | linear_combination v
  obtain ⟨t,ht⟩ := align n d0 d1 d2
  exact (f t ht).elim

theorem coordinates (hp : PlanarFace S)
    (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hw : w ∈ S) :
    ∃ u t : ℝ, w-a = u • (b-a) + t • (c-a) := by
  have vol : SmallLock.volume4 a b c w = 0 := by
    by_contra h
    exact SmallLock.nonplanar4 ha.1 hb.1 hc.1 hw h hp
  refine split_plane (sub_ne_zero.mpr ab.symm) ?_ vol
  intro t e
  have eq : mix3 a b t = c := by
    rw [show mix3 a b t = t • (b-a) + a by ext <;> simp [mix3] <;> ring,← e,sub_add_cancel]
  have h : mix3 a b t ∈ S := eq.symm ▸ hc.1
  exact (extreme_edge hc ⟨t,between ha hb ab t h,eq⟩ ha.1 hb.1).elim ac.symm bc.symm

end SurfaceExact.Polygon
