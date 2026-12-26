import StripPositiveSchedule
noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

def CoordsFit (Z : Scheme I) (S : Scale I r D) (M : ℝ) :=
  ∀ q i, ∀ x ∈ Z.zone S i, len (point (Z.spatial S q i x)) ≤ M

def perSupport (ε M : ℝ) := 4*M*ε
def perBlade (ε M : ℝ) := (2+14*M)*ε
def drift (I : SingleCut.Instance n) (ε M : ℝ) :=
  ε + perBlade ε M + ((groups I:ℝ)+1) * perSupport ε M

theorem rotate_idle (F : Frame) (P : Point) :
    (rotate F 0).move (point P) = point P := by
  ext <;> simp [rotate,spin,Pivot.move,add,transform,sm,sub]

theorem nominal_rotation (b : Blade I) (q v : Blade I → ℝ) (x : SaddlePolygon.Point) :
    (rotate (Z.frame S (.inr b)) (Z.angle S 0 v (.inr b) - Z.angle S 0 q (.inr b))).move
      (point (Z.spatial S q (.inr b) x)) = point (Z.spatial S v (.inr b) x) := by
  apply (show Function.Injective coords from fun p q e => congrArg point e)
  apply (Z.frame S (.inr b)).basis.injective
  apply (TriangleTree.Book.Jacket.Basis.radial (Z.frame S (.inr b)) _ _).trans
  rcases b with l|k
  · exact (Front.soundL Z S l).compare (q (.inl l)) (v (.inl l)) x
  exact (Front.soundR Z S k).compare (q (.inr k)) (v (.inr k)) x

theorem old_range {q : Blade I → ℝ} (h : Front.Stage Z S q) (b : Blade I) :
    Z.angle S 0 q (.inr b) ∈ Set.Icc (4*π/9) π := by
  rcases b with l|k
  · exact (Front.soundL Z S l).phase (Front.phase_read Z S h (.inl l))
  exact (Front.soundR Z S k).phase (Front.phase_read Z S h (.inr k))

namespace Setup
variable (B : Setup Z S ε M) (A : Script Z S)

theorem support_step (h : u ∈ UnitRange) (p : DividerTree.Support (groups I))
    (P Q : Point) (hq : len (point Q) ≤ M) :
    sep (point ((B.get A (.inl p)).rotate t false u P)) (point Q)
      ≤ sep (point P) (point Q) + perSupport ε M := by
  let F := B.raw (.inl p)
  let j := B.get A (.inl p)
  have c : Change 0 0 ε (rotate F (j.angle u-j.start)) (rotate F 0) :=
    rotation_change (sep_self _).le (sep_self _).le (by rw [sub_zero]; exact B.increment A h p)
  have e := c.step (point P) (point Q)
  rw [rotate_idle] at e
  rw [actual (B.frame A _)]
  apply e.trans
  have z : sep (point Q) (rotate F 0).o ≤ 2*M :=
    (sub_le _ _).trans (by rw [two_mul]; exact add_le_add hq (B.supportSize p))
  unfold perSupport
  linarith only [mul_le_mul_of_nonneg_left z B.positive.le]

theorem support_travel (h : u ∈ UnitRange) (p : DividerTree.Support (groups I))
    (P Q : Point) (hq : len (point Q) ≤ M) :
    sep (point (SaddleShell.DividerMotion.run t false u (B.walk A (.inl p)) P)) (point Q)
      ≤ sep (point P) (point Q) + (Z.grade (.inl p):ℝ)*perSupport ε M := by
  cases p with
  | none =>
    rw [show Sum.inl none = Scheme.root I from rfl,B.root]
    change _ ≤ _ + ((0:ℕ):ℝ)*_
    simp [SaddleShell.DividerMotion.run]
  | some g =>
    obtain ⟨s,i⟩ := g
    let w := DividerSpine.before s i
    have e : Z.link (.inl w) (.inl (some (s,i))) := ⟨s,i,rfl,rfl⟩
    rw [B.step A e,SaddleShell.DividerMotion.run,← Z.rank e,Nat.cast_add,Nat.cast_one]
    refine (support_travel h w _ _ hq).trans ?_
    linarith only [B.support_step A (t:=t) h (some (s,i)) P Q hq]
termination_by DividerTree.supportDepth p
decreasing_by exact (Z.rank e).le

theorem blade_step (h : u ∈ UnitRange) (g : Front.Stage Z S (A.q u)) (fit : CoordsFit Z S M)
    (b : Blade I) (P : Point) {x : SaddlePolygon.Point} (hx : x ∈ Z.zone S (.inr b)) :
    sep (point ((B.get A (.inr b)).rotate t false u P)) (point (Z.spatial S (A.q u) (.inr b) x))
      ≤ sep (point P) (point (Z.spatial S (homeAt I r) (.inr b) x)) + perBlade ε M := by
  let i : Tile I := .inr b
  let j := B.get A i
  let f := fun v => Z.angle S 0 (A.q v) i
  have d : |(j.angle u-j.start) - (f u - f 0)| ≤ ε := by
    apply (adjust_bound (a:=f) (B.base i) h (old_range g b)).trans
    unfold f
    rw [A.start]
    exact B.offsets b
  have r0 : f 0 = Z.angle S 0 (homeAt I r) i := by unfold f; rw [A.start]
  rw [r0] at d
  let Q := point (Z.spatial S (homeAt I r) i x)
  have c := rotation_change (B.anchors b) (B.axes b) d
  have z := c.step (point P) Q
  change sep _ ((rotate (Z.frame S (.inr b))
    (Z.angle S 0 (A.q u) (.inr b) - Z.angle S 0 (homeAt I r) (.inr b))).move
      (point (Z.spatial S (homeAt I r) (.inr b) x))) ≤ _ at z
  rw [nominal_rotation] at z
  rw [actual (B.frame A _)]
  apply z.trans
  have f0 : sep Q (Z.frame S (.inr b)).origin ≤ 2*M :=
    (sub_le _ _).trans (by rw [two_mul]; exact add_le_add (fit _ _ x hx) (B.bladeSize b))
  change sep (point P) Q + (2*ε + (5*ε+2*ε)*sep Q (Z.frame S (.inr b)).origin)
    ≤ sep (point P) Q + _
  unfold perBlade
  linarith only [mul_le_mul_of_nonneg_left f0 B.positive.le]

theorem front (h : u ∈ UnitRange) (g : Front.Stage Z S (A.q u)) (fit : CoordsFit Z S M)
    {i : Tile I} {P : Point} {x : SaddlePolygon.Point} (hx : x ∈ Z.zone S i)
    (p : sep (point P) (point (Z.spatial S (homeAt I r) i x)) ≤ ε) :
    sep (point (SaddleShell.DividerMotion.run t false u (B.walk A i) P))
        (point (Z.spatial S (A.q u) i x)) ≤ drift I ε M := by
  have ep := B.positive
  have mp := B.room
  have w (v : Tile I) : (Z.grade v:ℝ)*perSupport ε M ≤ ((groups I:ℝ)+1)*perSupport ε M := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast Z.depth_bound v)
    unfold perSupport
    positivity
  rcases i with a|b
  · have hq := fit (A.q u) (.inl a) x hx
    have p' : sep (point P) (point (Z.spatial S (A.q u) (.inl a) x)) ≤ ε := by
      simp only [Scheme.spatial,Sum.elim_inl] at p ⊢
      exact p
    have h0 : 0 ≤ perBlade ε M := by unfold perBlade; positivity
    exact (B.support_travel A (t:=t) h a P _ hq).trans
      (add_le_add (p'.trans (le_add_of_nonneg_right h0)) (w (.inl a)))
  have k : Z.link (.inl (Z.D.mount b)) (.inr b) := rfl
  rw [B.step A k,SaddleShell.DividerMotion.run]
  have hq := fit (A.q u) (.inr b) x hx
  have z := B.blade_step A (t:=t) h g fit b P hx
  exact (B.support_travel A (t:=t) h (Z.D.mount b) ((B.get A (.inr b)).rotate t false u P)
    _ hq).trans (add_le_add (z.trans (add_le_add p le_rfl)) (w (.inl (Z.D.mount b))))

#print axioms front
end Setup
end SaddleMount.Strip.Positive
end
