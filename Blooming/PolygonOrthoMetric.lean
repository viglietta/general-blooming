import PolygonOrthoOutput

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary

def d2 (p q : Point) := (p.1-q.1)^2 + (p.2-q.2)^2

structure Iso where
  f : Point → Point
  affine : ∀ p q u, f (mix p q u) = mix (f p) (f q) u
  metric : ∀ p q, d2 (f p) (f q) = d2 p q

namespace Iso
variable (J : Iso)

def chart : Chart where
  f := J.f
  affine := J.affine
  inj := by
    intro p q h
    have e := J.metric p q
    rw [h] at e
    simp only [d2,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at e
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

theorem det_sq : J.chart.det^2 = 1 := by
  let C := J.chart
  have a : C.x.1^2+C.x.2^2 = 1 := (J.metric (1,0) (0,0)).trans (by norm_num [d2])
  have b : C.y.1^2+C.y.2^2 = 1 := (J.metric (0,1) (0,0)).trans (by norm_num [d2])
  have h : d2 (C.f (1,0)) (C.f (0,1)) = 2 :=
    (J.metric _ _).trans (by norm_num [d2])
  have e : (C.x.1-C.y.1)^2 + (C.x.2-C.y.2)^2 = 2 := by
    simp only [Chart.x,Chart.y,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
    exact h
  have c : C.x.1*C.y.1 + C.x.2*C.y.2 = 0 := by linarith
  change (C.x.1*C.y.2 - C.x.2*C.y.1)^2 = _
  rw [show (C.x.1*C.y.2 - C.x.2*C.y.1)^2 =
    (C.x.1^2+C.x.2^2)*(C.y.1^2+C.y.2^2)-(C.x.1*C.y.1 + C.x.2*C.y.2)^2 by ring,
    a,b,c]
  norm_num

variable {K : Set Point} (P : Outline K) (i : P.Vertex)

theorem signed (zero : (J.f i.val).1 = 0) (zero' : (J.f (P.next i).val).1 = 0)
    (positive : ∀ z ∈ K, 0 ≤ (J.f z).1) (shift : P.Vertex → ℝ) (p : Point) :
    (P.side shift i).slack p.1 p.2 0 = (J.f p).1 := by
  let d := (J.f i.val).2-(J.f (P.next i).val).2
  have id (q : Point) : J.chart.det * turn i.val (P.next i).val q = d * (J.f q).1 := by
    rw [← J.chart.scale]
    change turn (J.f i.val) (J.f (P.next i).val) (J.f q) = _
    rw [turn,zero,zero']
    unfold d
    ring
  have len : d^2 = (J.chart.det * P.len i)^2 := by
    have h := J.metric i.val (P.next i).val
    rw [d2,d2,zero,zero',sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    rw [mul_pow,J.det_sq,one_mul,Outline.len,Real.sq_sqrt (by positivity)]
    exact h.trans (by ring)
  have sign : d = J.chart.det * P.len i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp len with eq|eq
    · exact eq
    · let k := P.prev i
      have u := id k.val
      rw [eq,neg_mul,mul_assoc,← mul_neg] at u
      have v := mul_left_cancel₀ J.chart.regular u
      have h : 0 < turn i.val (P.next i).val k.val :=
        (P.edge_next i).support _ (P.edge_prev i).diff.symm (P.distinct i).symm
      linarith only [h,v,mul_nonneg (P.len_pos i).le (positive _ (P.mem k))]
  have u := id p
  rw [sign,mul_assoc] at u
  rw [P.slack_formula,mul_left_cancel₀ J.chart.regular u,mul_div_cancel_left₀ _ (P.len_pos i).ne']

theorem normal (C : Chart)
    (zero : (J.f (C.f i.val)).1 = 0) (zero' : (J.f (C.f (P.next i).val)).1 = 0)
    (positive : ∀ z ∈ K, 0 ≤ (J.f (C.f z)).1) (shift : (C.convert P).Vertex → ℝ)
    (p : Point) : ((C.convert P).side shift (C.start P i)).slack p.1 p.2 0 = (J.f p).1 := by
  apply J.signed
  · unfold Chart.start
    split
    · exact zero
    · exact zero'
  · unfold Chart.start
    rcases C.regular.lt_or_gt with h|h
    · simp only [h.not_gt,ite_false,C.reverse P h]
      exact zero
    · simp only [h,ite_true,C.forward P h]
      exact zero'
  · rintro _ ⟨x,hx,rfl⟩
    exact positive x hx

def reflected : Iso where
  f p := (-p.1,p.2)
  affine p q u := by ext <;> simp only [mix]; ring
  metric p q := by simp only [d2]; ring

end Iso
#print axioms SaddlePolygon.Ortho.Iso.signed
end SaddlePolygon.Ortho
