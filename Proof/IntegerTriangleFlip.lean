import SolverDeformGap

noncomputable section
namespace SaddleMount.TrianglePair.Flip
open TriangleTree.Deform SaddleShell
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ
  w : α → ℝ

namespace Quad

def support (f : Quad α) : Set α := {f.a, f.b, f.c, f.d}
def face₁ (f : Quad α) : Set α := {f.a, f.b, f.c}
def face₂ (f : Quad α) : Set α := {f.a, f.c, f.d}

def misses (f : Quad α) (s : Set α) := f.a ∉ s ∨ f.c ∉ s

def amount (f : Quad α) (u : α → ℝ) := min (u f.a / f.x) (u f.c / f.y)

def back (f : Quad α) (u : α → ℝ) := min (u f.b / f.z) (u f.d / f.t)

def old (f : Quad α) (u : α → ℝ) := u - f.back u • f.w

structure Legal (f : Quad α) (p : α → Point) (R : ℝ) : Prop where
  px : 0 < f.x
  py : 0 < f.y
  pz : 0 < f.z
  pt : 0 < f.t
  lx : 1 ≤ R*f.x
  ly : 1 ≤ R*f.y
  a : f.w f.a = -f.x
  b : f.w f.b = f.z
  c : f.w f.c = -f.y
  d : f.w f.d = f.t
  out : ∀ i ∉ f.support, f.w i = 0
  bounded : ∀ i, |f.w i| ≤ 1
  balance : total f.w = 0
  planar : place p f.w = 0

variable {p : α → Point} {R : ℝ} {f : Quad α} {u v : α → ℝ}

theorem Legal.zero (h : f.Legal p R) (hu : ∀ i, 0 ≤ u i) (a : u f.a = 0 ∨ u f.c = 0) :
    f.amount u = 0 := by
  unfold amount
  rcases a with e|e
  · rw [e,zero_div,min_eq_left (div_nonneg (hu _) h.py.le)]
  · rw [e,zero_div,min_eq_right (div_nonneg (hu _) h.px.le)]

theorem Legal.positive (h : f.Legal p R) (hu : ∀ i, 0 ≤ u i) :
    ∀ i, 0 ≤ f.old u i := by
  have b : 0 ≤ f.back u :=
    le_min (div_nonneg (hu _) h.pz.le) (div_nonneg (hu _) h.pt.le)
  intro i
  simp only [old, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases m : i ∈ f.support
  · rcases m with rfl|rfl|rfl|e
    · rw [h.a,mul_neg,sub_neg_eq_add]
      exact add_nonneg (hu _) (mul_nonneg b h.px.le)
    · rw [h.b]
      exact sub_nonneg.mpr ((le_div_iff₀ h.pz).mp (min_le_left _ _))
    · rw [h.c,mul_neg,sub_neg_eq_add]
      exact add_nonneg (hu _) (mul_nonneg b h.py.le)
    · change i = f.d at e
      rw [e,h.d]
      exact sub_nonneg.mpr ((le_div_iff₀ h.pt).mp (min_le_right _ _))
  rw [h.out i m,mul_zero,sub_zero]
  exact hu i

theorem Legal.changes (h : f.Legal p R) (hu : ∀ i, 0 ≤ u i)
    (a : u f.a = 0 ∨ u f.c = 0) : f.amount (f.old u) = f.back u := by
  have calc₁ : f.old u f.a / f.x = u f.a / f.x + f.back u := by
    simp only [old,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.a,mul_neg,sub_neg_eq_add,
      add_div,mul_div_cancel_right₀ _ h.px.ne']
  have calc₂ : f.old u f.c / f.y = u f.c / f.y + f.back u := by
    simp only [old,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.c,mul_neg,sub_neg_eq_add,
      add_div,mul_div_cancel_right₀ _ h.py.ne']
  rw [amount,calc₁,calc₂,min_add_add_right]
  exact (congrArg (· + f.back u) (h.zero hu a)).trans (zero_add _)

theorem Legal.deleted (h : f.Legal p R) (u : α → ℝ) : f.old u f.b = 0 ∨ f.old u f.d = 0 := by
  rcases le_total (u f.b / f.z) (u f.d / f.t) with b|d
  · left
    simp only [old,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,back,min_eq_left b,h.b,
      div_mul_cancel₀ _ h.pz.ne',sub_self]
  · right
    simp only [old,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,back,min_eq_right d,h.d,
      div_mul_cancel₀ _ h.pt.ne',sub_self]

theorem Legal.same (h : f.Legal p R) (u : α → ℝ) :
    total (f.old u) = total u ∧ place p (f.old u) = place p u := by
  have a (x y : α → ℝ) : place p (x-y) = place p x - place p y := by
    simp only [place,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  constructor
  · have e := h.balance
    unfold total at e
    simp only [old,total,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,e,mul_zero,sub_zero]
  · rw [old,a,scaled,h.planar,smul_zero,sub_zero]

theorem Legal.lip (h : f.Legal p R) {S : ℝ} (hs : 0 ≤ S) (a : ∀ i, u i - v i ≤ S) :
    f.amount u - f.amount v ≤ R*S := by
  have aux (i : α) (x : ℝ) (px : 0 < x) (lx : 1 ≤ R*x) :
      u i / x ≤ R*S + v i / x := by
    rw [← sub_le_iff_le_add, ← sub_div,div_le_iff₀ px,mul_right_comm]
    exact (a i).trans (le_mul_of_one_le_left hs lx)
  rw [sub_le_iff_le_add,amount,amount,add_min]
  exact le_min ((min_le_left _ _).trans (aux _ _ h.px h.lx))
    ((min_le_right _ _).trans (aux _ _ h.py h.ly))

end Quad

#print axioms Quad.Legal.same
#print axioms Quad.Legal.changes

end SaddleMount.TrianglePair.Flip
