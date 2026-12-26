import DividerMotion

noncomputable section
namespace SaddleShell.DividerMotion
open Real Set
variable {t σ u a b : ℝ} {P Q R : Point}

theorem add_cost (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : sqDist P Q ≤ a^2) (k : sqDist Q R ≤ b^2) :
    sqDist P R ≤ (a+b)^2 := by
  rcases ha.eq_or_lt with he|ha'
  · subst a
    have e : P = Q := by
      apply Dock.sq_eq
      unfold sqDist at h ⊢
      exact le_antisymm (by simpa using h) (by positivity)
    simpa [e] using k
  rcases hb.eq_or_lt with he|hb'
  · subst b
    have e : Q = R := by
      apply Dock.sq_eq
      unfold sqDist at k ⊢
      exact le_antisymm (by simpa using k) (by positivity)
    simpa [e] using h
  apply le_of_mul_le_mul_left _ (mul_pos ha' hb')
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg hb (add_nonneg ha hb))
  have h2 := mul_le_mul_of_nonneg_left k (mul_nonneg ha (add_nonneg ha hb))
  unfold sqDist at h1 h2 ⊢
  linarith only [h1,h2,
    sq_nonneg (b*(P.1-Q.1)-a*(Q.1-R.1)),
    sq_nonneg (b*(P.2.1-Q.2.1)-a*(Q.2.1-R.2.1)),
    sq_nonneg (b*(P.2.2-Q.2.2)-a*(Q.2.2-R.2.2))]

structure Joint where
  frame : Point ≃ₜ Point
  rigid : ∀ P Q, sqDist (frame P) (frame Q) = sqDist P Q
  start : ℝ
  initial : Initial start
  angle : ℝ → ℝ
  cont : Continuous angle
  zero : angle 0 = start
  finish : angle 1 = π

namespace Joint
variable (J : Joint)
def dx (t : ℝ) (rear : Bool) := if rear then inset J.start t t else 0
def dy (t : ℝ) (rear : Bool) := if rear then t else 0

def rotate (t : ℝ) (rear : Bool) (u : ℝ) (P : Point) :=
  J.frame.symm (turn (J.dx t rear) (dy t rear) (J.angle u-J.start) (J.frame P))

@[simp] theorem rotate_zero (t : ℝ) (rear : Bool) (P : Point) : J.rotate t rear 0 P = P := by
  simp [rotate,J.zero]

theorem rotate_cont (t : ℝ) (rear : Bool) (P : ℝ → Point) (hp : Continuous P) :
    Continuous (fun u => J.rotate t rear u (P u)) := by
  have hc := J.cont
  have hf := J.frame.continuous.comp hp
  apply J.frame.symm.continuous.comp
  change Continuous fun u => turn _ _ _ ((J.frame ∘ P) u)
  unfold turn
  fun_prop

theorem rotate_rigid (t : ℝ) (rear : Bool) (u : ℝ) (P Q : Point) :
    sqDist (J.rotate t rear u P) (J.rotate t rear u Q) = sqDist P Q := by
  rw [← J.rigid]
  simp only [rotate,Homeomorph.apply_symm_apply,turn_rigid,J.rigid]

theorem cost (t u : ℝ) (P : Point) :
    sqDist (J.rotate t true u P) (J.rotate t false u P) =
    2*(1-cos (J.angle u-J.start))*((inset J.start t t)^2+t^2) := by
  rw [← J.rigid]
  simp [rotate,dx,dy,axes_cost]

theorem free_cost (ht : 0 < t) (u : ℝ) (P : Point) :
    sqDist (J.rotate t true u P) (J.rotate t false u P) ≤ (4*t)^2 := by
  rw [J.cost]
  have h := J.initial.size ht
  exact (mul_le_mul (show 2*(1-cos (J.angle u-J.start)) ≤ 4 by
    linarith [neg_one_le_cos (J.angle u-J.start)]) h.2 (by positivity)
    (by norm_num)).trans_eq (by ring)

theorem small_cost (ht : 0 < t) (hσ : σ ≤ 1) (h : |J.angle u-J.start| ≤ σ)
    (P : Point) : sqDist (J.rotate t true u P) (J.rotate t false u P) ≤ (3*σ*t)^2 := by
  rw [J.cost]
  let θ := J.angle u-J.start
  have hs : |θ| ≤ 1 := h.trans hσ
  have h4 : |θ|^4 ≤ |θ|^2 := by
    rw [show 4 = 2+2 by decide,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)
  have h2 : |θ|^2 ≤ σ^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hl : 2*(1-cos θ) ≤ 2*σ^2 := by
    have he := (abs_le.mp (cos_bound hs)).1
    linarith [sq_abs θ,sq_nonneg θ]
  have hh := mul_le_mul hl (J.initial.size ht).2
    (show 0 ≤ inset J.start t t ^ 2 + t^2 by positivity) (by positivity)
  unfold θ at hh
  linarith [sq_nonneg (σ*t)]

theorem ray_section (t : ℝ) (rear : Bool) {r : ℝ}
    (h : xy (J.frame P) = ray (J.dx t rear) (dy t rear) J.start r) (u : ℝ) :
    xy (J.frame (J.rotate t rear u P)) =
      ray (J.dx t rear) (dy t rear) (J.angle u) r := by
  rw [rotate,Homeomorph.apply_symm_apply]
  have hh := turn_ray (J.dx t rear) (dy t rear) (J.angle u-J.start) J.start r (J.frame P).2.2
  rw [show J.start+(J.angle u-J.start) = J.angle u by ring,← h] at hh
  exact congrArg xy hh

theorem centered (t : ℝ) (rear : Bool)
    (h : xy (J.frame P) = (J.dx t rear,dy t rear)) (u : ℝ) : J.rotate t rear u P = P := by
  have hx : (J.frame P).1 = J.dx t rear := congrArg Prod.fst h
  have hy : (J.frame P).2.1 = dy t rear := congrArg Prod.snd h
  apply J.frame.injective
  simp [rotate,turn,hx,hy]
  rw [← hx,← hy]
end Joint

def run (t : ℝ) (rear : Bool) (u : ℝ) : List Joint → Point → Point
  | [],P => P
  | J::L,P => run t rear u L (J.rotate t rear u P)

variable {L : List Joint}
theorem run_zero (t : ℝ) (rear : Bool) (L : List Joint) (P : Point) :
    run t rear 0 L P = P := by
  induction L with
  | nil => rfl
  | cons J L ih => simp only [run,J.rotate_zero,ih]

theorem run_cont (t : ℝ) (rear : Bool) (L : List Joint)
    (P : ℝ → Point) (hp : Continuous P) :
    Continuous (fun u => run t rear u L (P u)) := by
  induction L generalizing P with
  | nil => exact hp
  | cons J L ih => exact ih _ (J.rotate_cont t rear P hp)

theorem run_rigid (t : ℝ) (rear : Bool) (u : ℝ) (L : List Joint) (P Q : Point) :
    sqDist (run t rear u L P) (run t rear u L Q) = sqDist P Q := by
  induction L generalizing P Q with
  | nil => rfl
  | cons J L ih => rw [run,run,ih,J.rotate_rigid]

theorem run_injective (t : ℝ) (rear : Bool) (u : ℝ) (L : List Joint) :
    Function.Injective (run t rear u L) := by
  intro P Q h
  apply Dock.sq_eq
  rw [← run_rigid t rear u L P Q,h]
  simp [sqDist]

theorem run_error (ht : 0 < t) (hσ : 0 ≤ σ) (h1 : σ ≤ 1)
    (h : ∀ J ∈ L, |J.angle u-J.start| ≤ σ) (P : Point) :
    sqDist (run t true u L P) (run t false u L P) ≤
      ((L.length:ℝ)*(3*σ*t))^2 := by
  induction L generalizing P with
  | nil => simp [run,sqDist]
  | cons J L ih =>
    have hL := ih (fun K hk => h K (List.mem_cons_of_mem _ hk)) (J.rotate t true u P)
    have hJ := J.small_cost ht h1 (h J (by simp)) P
    rw [← run_rigid t false u L] at hJ
    simpa only [run,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      add_cost (by positivity) (by positivity) hL hJ

def Shallow (L : List Joint) (u : ℝ) : Prop :=
  ∃ σ ∈ Icc (0:ℝ) 1, 60*(L.length:ℝ)*σ ≤ 1 ∧
    ∀ J ∈ L, |J.angle u-J.start| ≤ σ

theorem Shallow.bound (h : Shallow L u) (ht : 0 < t) (P : Point) :
    sqDist (run t true u L P) (run t false u L P) ≤ (t/20)^2 := by
  obtain ⟨σ,⟨h0,h1⟩,hsize,h⟩ := h
  exact (run_error ht h0 h1 h P).trans (pow_le_pow_left₀ (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right hsize ht.le]) _)

theorem Shallow.separated (h : Shallow L u) (ht : 0 < t)
    (hPQ : (t/20)^2 < sqDist P Q) :
    run t false u L P ≠ run t true u L Q := by
  intro e
  rw [← run_rigid t false u L P Q,e] at hPQ
  exact (h.bound ht Q).not_gt hPQ

#print axioms run_error
#print axioms Shallow.separated
end SaddleShell.DividerMotion
