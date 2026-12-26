import DividerMotionOffset

noncomputable section
namespace SaddleShell.DividerMotion
open Real Set EndShift

variable {μ t p : ℝ} {A B : Plate μ t} {J : Joint}

namespace Joint.Fit
variable (F : J.Fit A B)
  {i j : A.Edge} {k l : B.Edge}

def Transfer (i : A.Edge) (k : B.Edge) :=
  (B.K k).shift = adjust (B.K F.child) (B.K k) (inset J.start t t)
    (EndShift.run (A.K F.parent) (A.K i) (inset J.start t t) (A.K i).shift)

theorem rear (a : Corner A.K μ F.parent i) (b : Corner A.K μ F.parent j)
    (c : Corner B.K μ F.child k) (d : Corner B.K μ F.child l)
    (ne : j ≠ i) (ne' : l ≠ k)
    (left : world A.E a t 0 = world B.E c t 0)
    (right : world A.E b t 0 = world B.E d t 0)
    (hm : F.Transfer i k) : world A.E a t 1 = world B.E c t 1 := by
  have hp := A.F.small.1
  have hl : (A.K F.parent).shift = -inset J.start t t := neg_eq_iff_eq_neg.mp F.pShift
  have hk : (B.K F.child).shift = -inset J.start t t := neg_eq_iff_eq_neg.mp F.cShift
  have dj := corner_dist a b t hp ne hl (solve (abs_pos.mp (hp.trans_le a.angle))).symm
  have dn := corner_dist c d t hp ne' hk hm
  have el : sqDist (pos a t 0) (pos b t 0) = sqDist (pos c t 0) (pos d t 0) := by
    unfold world at left right
    rw [← A.E.rigid,left,right,B.E.rigid]
  apply J.frame.injective
  apply locate (X := J.frame (world A.E a t 0)) (Y := J.frame (world A.E b t 0))
  · change xy _ = xy _
    rw [world,world,F.left,F.right,shifted a hp hl,shifted c hp hk]
    simp only [pos,one_mul]
    exact (J.initial.miter t).symm
  · change xy _ = _
    rw [world,F.left,at_front]
  · change xy _ = _
    rw [world,F.left,at_front]
  · intro eq
    have eq' := A.E.injective (J.frame.injective eq)
    have bad : sqDist (pos a t 0) (pos b t 0) = 0 := by
      rw [eq']
      simp [sqDist]
    have hpos := dj.1
    rw [bad,sqrt_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [J.rigid,J.rigid]
    calc
      _ = sqDist (pos a t 1) (pos a t 0) := A.E.rigid _ _
      _ = sqDist (pos c t 1) (pos c t 0) := by rw [dj.2.1,dn.2.1]
      _ = _ := by rw [left];exact (B.E.rigid _ _).symm
  · rw [J.rigid,J.rigid]
    calc
      _ = sqDist (pos a t 1) (pos b t 0) := A.E.rigid _ _
      _ = sqDist (pos c t 1) (pos d t 0) := by rw [dj.2.2,dn.2.2,el]
      _ = _ := by rw [right];exact (B.E.rigid _ _).symm

end Joint.Fit

namespace Plate

structure Ends (A : Plate μ t) (e : A.Edge) where
  i : A.Edge
  j : A.Edge
  a : Corner A.K μ e i
  b : Corner A.K μ e j
  ne : i ≠ j

namespace Ends
variable {e : A.Edge} (E : A.Ends e)

def atP (u p : ℝ) : Point :=
  ((1-u)*E.a.X p+u*E.b.X p,(1-u)*E.a.Y p+u*E.b.Y p,p)
def atWorld (u p : ℝ) := A.E.f (placed t (E.atP u p))

theorem interpolate (u p : ℝ) :
    E.atWorld u p =
      mix3 (mix3 (world A.E E.a t 0) (world A.E E.a t 1) p)
        (mix3 (world A.E E.b t 0) (world A.E E.b t 1) p) u := by
  unfold atWorld world
  rw [← A.E.affine,← A.E.affine,← A.E.affine]
  apply congrArg A.E.f
  simp only [atP,mix3,placed,pos,Corner.X,Corner.Y,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem side {u p : ℝ} (hu : u ∈ UnitRange) (hp : p ∈ UnitRange) :
    OnSide A.K e (E.atP u p).1 (E.atP u p).2.1 p :=
  (A.F.edge_exact E.a E.b E.ne hp).mpr ⟨u,hu,rfl,rfl⟩

theorem covers {P : Point} (h : OnSide A.K e P.1 P.2.1 P.2.2) :
    ∃ u ∈ UnitRange, P = E.atP u P.2.2 := by
  obtain ⟨u,hu,hx,hy⟩ := (A.F.edge_exact E.a E.b E.ne h.1.1).mp h
  exact ⟨u,hu,Prod.ext hx (Prod.ext hy rfl)⟩

end Ends
end Plate

namespace Joint.Fit
variable {F : J.Fit A B}

structure Seam (F : J.Fit A B) where
  root : A.Ends F.parent
  tip : B.Ends F.child
  left : world A.E root.a t 0 = world B.E tip.a t 0
  right : world A.E root.b t 0 = world B.E tip.b t 0
  transmitL : F.Transfer root.i tip.i
  transmitR : F.Transfer root.j tip.j

namespace Seam
variable (S : F.Seam)

theorem joint (u p : ℝ) : S.root.atWorld u p = S.tip.atWorld u p := by
  rw [S.root.interpolate,S.tip.interpolate,S.left,S.right,
    F.rear _ _ _ _ S.root.ne.symm S.tip.ne.symm S.left S.right S.transmitL,
    F.rear _ _ _ _ S.root.ne S.tip.ne S.right S.left S.transmitR]

theorem exact_contact {P Q : Point} (hp : P ∈ cell A.K) (hq : Q ∈ cell B.K) :
    A.E.f (placed t P) = B.E.f (placed t Q) ↔
      ∃ u ∈ UnitRange, ∃ p ∈ UnitRange, P = S.root.atP u p ∧ Q = S.tip.atP u p := by
  constructor
  · intro h
    obtain ⟨he,_,_⟩ := F.closed hp hq h
    obtain ⟨u,hu,hu'⟩ := S.root.covers he
    refine ⟨u,hu,P.2.2,hp.1,hu',Panel.same_place A.thick (B.E.injective ?_)⟩
    exact (h.symm.trans (congrArg (fun X => A.E.f (placed t X)) hu')).trans (S.joint _ _)
  · rintro ⟨u,_,p,_,rfl,rfl⟩
    exact S.joint _ _

theorem retain {ι : Type*} {T : Tree ι μ t} (D : T.Bridge)
    (h : ∀ v ∈ UnitRange, T.Safe v) {i j : ι} {J : Joint}
    {F : J.Fit (T.plate i) (T.plate j)} (S : F.Seam)
    (x : (T.plate i).Mark) (y : (T.plate j).Mark)
    (hx : x.mode = none) (hy : y.mode = none)
    (u p : ℝ) (h1 : x.pos = S.root.atP u p) (h2 : y.pos = S.tip.atP u p)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 4) : D.bloom x v = D.bloom y v := by
  apply D.bloom_retains h x y (.inl hx) (.inl hy) _ hv
  rw [D.bloom_start,D.bloom_start,h1,h2]
  exact S.joint _ _

end Seam
end Joint.Fit
#print axioms Joint.Fit.Seam.exact_contact
#print axioms Joint.Fit.Seam.retain
end SaddleShell.DividerMotion
