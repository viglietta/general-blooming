import SolverShellShiftSupport

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open SaddleKin SaddleMount.DividerPose.Stability SaddleShell
open Real Set
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {P Q U V : SaddleShell.Point} {E η : ℝ}

theorem cost_sq (p : SaddleMount.DividerPose.Stability.Near E (point U) (point P)) :
    sqDist U P ≤ 3*E^2 := by
  have e {x y : ℝ} (h : |x-y| ≤ E) : (x-y)^2 ≤ E^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  change |U.1-P.1| ≤ E ∧ |U.2.1-P.2.1| ≤ E ∧ |U.2.2-P.2.2| ≤ E at p
  unfold sqDist
  linarith only [e p.1,e p.2.1,e p.2.2]

theorem robust_pair (he : 0 ≤ E) (h : 8*E ≤ η) (p : sqDist U P ≤ 3*E^2)
    (q : sqDist V Q ≤ 3*E^2) (sep : η^2 ≤ sqDist P Q) :
    E^2 ≤ sqDist U V := by
  have c := sq_triangle P U Q
  rw [sq_symm P U] at c
  have g := pow_le_pow_left₀ (by positivity) h 2
  linarith only [p,q,sep,c,g,sq_triangle U V Q,sq_nonneg E]

theorem robust_side (he : 0 ≤ E) (h : 8*E ≤ η) (p : sqDist U P ≤ 3*E^2)
    (sep : P.1 ≤ -η) : U.1 ≤ -E := by
  have s : (U.1-P.1)^2 ≤ 3*E^2 := by
    unfold sqDist at p
    linarith only [p,sq_nonneg (U.2.1-P.2.1),sq_nonneg (U.2.2-P.2.2)]
  have d : U.1-P.1 ≤ 2*E := by
    by_contra! bad
    have l := mul_pos (sub_pos.mpr bad)
      (show 0 < U.1-P.1+2*E by linarith only [bad,he])
    linarith only [l,s,sq_nonneg E]
  linarith only [d,sep,h,he]

variable {n : ℕ} {I : SingleCut.Instance n} {k : ℕ} {D σ M : ℝ}
    {Z : Scheme I} {S : Scale I (front (bound I)) D}

def Fits (Z : Scheme I) (S : Scale I (front (bound I)) D) (M : ℝ) (q : Blade I → ℝ) :=
  ∀ i, ∀ x ∈ Z.zone S i, Within M (point (Z.spatial S q i x))

theorem robust_gap (room : RoomFor I D) (e : 2/(front (bound I))^3 ≤ M)
    (hk : 45*bits (bound I)+1 ≤ k) (h : σ ∈ Icc (0:ℝ) (bend k))
    (lo : tiny k ≤ E) (delta : drift (bound I) k M ≤ E) (high : 8*E ≤ η)
    {q : Blade I → ℝ} (p : Fits Z S M q) (nom : Z.Gap S η (rest I) q) :
    Z.Gap S (tiny k) (Scheme.bent I σ) q := by
  have he := (tiny_pos k).trans_le lo
  have cost (i : Tile I) (x : SaddlePolygon.Point) (hx : x ∈ Z.zone S i) :
      sqDist (Z.shifted S (Scheme.bent I σ) q i x) (Z.shifted S (rest I) q i x) ≤ 3*E^2 := by
    rw [Z.at_rest]
    apply cost_sq
    exact (follow_near Z S room e hk h (Z.host i) (p i x hx)).mono delta
  refine Scheme.Gap.shrink (η:=E) ?_ (tiny_pos k) lo
  refine ⟨he,?_,?_⟩
  · intro i j ne u v x hx y hy
    exact robust_pair he.le high (cost i x hx) (cost j y hy) (nom.apart i j ne u v x hx y hy)
  · intro i ne x hx
    apply robust_side he.le high _ (nom.dock i ne x hx)
    rw [S.dock.rigid]
    exact cost i x hx

#print axioms robust_gap
end FreeNet.Distributed.Twelve.ShellScale
