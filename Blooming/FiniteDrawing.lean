import FaceMotion

noncomputable section
namespace FiniteDrawing
open SaddleShell

abbrev Data (F : Type) := F → Finset (Point × Point)
variable {F : Type} (D : Data F)

def polygon (d : F) := convexHull ℝ (Prod.fst '' (↑(D d) : Set (Point × Point)))

def single (P : Point) (d : F) := ∀ e, P ∈ polygon D e → e = d

def legal (r : ContactPolicy) (d e : F) (P Q : Point) : Prop :=
  match r with
  | .original => P = Q
  | .openFaces => single D P d → single D Q e → d = e

structure Motion (r : ContactPolicy) where
  send : F → Point → ℝ → Point
  continuous : ∀ d, ∀ P ∈ polygon D d, Continuous (send d P)
  start : ∀ d, ∀ P ∈ polygon D d, send d P 0 = P
  finish : ∀ d, ∀ v ∈ D d, send d v.1 4 = v.2
  rigid : ∀ d, ∀ P ∈ polygon D d, ∀ Q ∈ polygon D d, ∀ t ∈ Set.Icc (0:ℝ) 4,
    sqDist (send d P t) (send d Q t) = sqDist P Q
  retains : ∀ d e, ∀ P ∈ polygon D d, P ∈ polygon D e →
    send d P 4 = send e P 4 → ∀ t ∈ Set.Icc (0:ℝ) 4, send d P t = send e P t
  safe : ∀ d e, ∀ P ∈ polygon D d, ∀ Q ∈ polygon D e, ∀ t ∈ Set.Icc (0:ℝ) 4,
    send d P t = send e Q t → legal D r d e P Q

def IsRigid (s : Set Point) (f : Point → Point) :=
  ∀ P ∈ s, ∀ Q ∈ s, sqDist (f P) (f Q) = sqDist P Q

theorem equal {P Q : Point} (h : sqDist P Q = 0) : P = Q := by
  unfold sqDist at h
  have h1 := sq_nonneg (P.1-Q.1)
  have h2 := sq_nonneg (P.2.1-Q.2.1)
  have h3 := sq_nonneg (P.2.2-Q.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> nlinarith

theorem variance (P Q R : Point) {a b : ℝ} (h : a+b=1) :
    sqDist R (a • P + b • Q) =
      a * sqDist R P + b * sqDist R Q - a*b * sqDist P Q := by
  rw [show a = 1-b by linarith]
  simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem weighted {s : Set Point} {f : Point → Point} (hf : IsRigid s f)
    {P Q : Point} (hp : P ∈ s) (hq : Q ∈ s)
    {a b : ℝ} (hs : a+b=1) (hz : a • P + b • Q ∈ s) :
    f (a • P + b • Q) = a • f P + b • f Q := by
  apply equal
  rw [variance _ _ _ hs, hf _ hz _ hp, hf _ hz _ hq, hf _ hp _ hq, ← variance _ _ _ hs]
  simp [sqDist]

theorem unique {s : Set Point} {f g : Point → Point} (hf : IsRigid (convexHull ℝ s) f)
    (hg : IsRigid (convexHull ℝ s) g) (h : ∀ P ∈ s, f P = g P) :
    ∀ P ∈ convexHull ℝ s, f P = g P := by
  let u := {P | P ∈ convexHull ℝ s ∧ f P = g P}
  have sub : s ⊆ u := fun P hp => ⟨subset_convexHull ℝ s hp,h P hp⟩
  have cv : Convex ℝ u := by
    rintro P ⟨hp,he⟩ Q ⟨hq,hk⟩ a b ha hb hs
    have hz := convex_convexHull ℝ s hp hq ha hb hs
    exact ⟨hz,by rw [weighted hf hp hq hs hz,weighted hg hp hq hs hz,he,hk]⟩
  exact fun _ hp => (convexHull_min sub cv hp).2

end FiniteDrawing
