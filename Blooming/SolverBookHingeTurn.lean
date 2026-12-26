import SolverSampleShellZip
import SolverBookDevelopFrame

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

open Blade (source source_spec)

def root (D t a r : ℝ) := (a*D+r,a*t)
def leaf (D t φ b s : ℝ) := (b*D+s*cos φ,b*t+s*sin φ)

structure Valid (D t φ : ℝ) : Prop where
  depth : 0 < t
  slope : 0 ≤ sin φ
  margin : 0 < D*sin φ - t*cos φ

theorem separate (h : Valid D t φ) (u : 0 ≤ r) (v : 0 ≤ s)
    (e : root D t a r = leaf D t φ b s) :
    a = b ∧ r = 0 ∧ s = 0 := by
  obtain ⟨l,k⟩ := Prod.mk.inj e
  have z : 0 ≤ a-b := by
    by_contra! m
    linarith only [mul_neg_of_neg_of_pos m h.depth,k,mul_nonneg v h.slope]
  have y : (a-b)*(D*sin φ - t*cos φ) + r*sin φ = 0 := by
    linear_combination sin φ*l - cos φ*k
  have g := mul_nonneg u h.slope
  have f : a-b ≤ 0 := by
    by_contra! m
    linarith only [mul_pos m h.margin,g,y]
  have ab := sub_eq_zero.mp (le_antisymm f z)
  subst b
  have q : s = 0 := by
    by_contra ne
    have m : sin φ = 0 := (mul_eq_zero.mp (show s*sin φ=0 by
      linarith only [k])).resolve_left ne
    have hh : -t*cos φ > 0 := by
      have j := h.margin
      rw [m] at j
      linarith only [j]
    have gt := mul_pos (lt_of_le_of_ne v (Ne.symm ne)) hh
    have l' : r = s*cos φ := add_left_cancel l
    rw [l'] at u
    linarith only [mul_nonneg h.depth.le u,gt]
  rw [q,zero_mul,add_zero] at l
  exact ⟨rfl,by linarith only [l],q⟩

def shuttle (E G : Placement) (X Y : Point) : Placement where
  f p := E.f X + (G.f p - G.f Y)
  cont := continuous_const.add (G.cont.sub continuous_const)
  rigid p q := by
    rw [← G.rigid p q]
    simp [sqDist]
  affine p q a := by
    rw [G.affine]
    ext <;> simp [mix3] <;> ring

theorem triple (E : Placement) (X Y Z : Point) :
    E.f (X + (Y - Z)) = E.f X + (E.f Y - E.f Z) := by
  have a := E.affine X Y (1/2)
  have b := E.affine (X + (Y-Z)) Z (1/2)
  rw [show mix3 (X + (Y-Z)) Z (1/2) = mix3 X Y (1/2) by
    ext <;> simp [mix3] <;> ring,a] at b
  simp only [mix3,Prod.mk.injEq] at b
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    linarith only [b.1,b.2.1,b.2.2]

variable {H J : Side} {E G : Placement} {rev : Bool}

structure Turns (E G : Placement) (H J : Side) (rev : Bool) (φ : ℝ) : Prop where
  sections : ∀ P Q, E.f P = G.f Q →
    plane rev H P = inLeaf φ (plane rev J Q).1 (plane rev J Q).2

theorem shifted (a : E.f P = (shuttle E G X Y).f Q) :
    P = X + (source E (G.f Q) - source E (G.f Y)) := by
  apply E.injective
  rw [triple,source_spec,source_spec]
  exact a

theorem shifted_section (m : Turns E G H J rev φ)
    (a : E.f P = (shuttle E G X Y).f Q)
    (i : plane rev H X = (b*D,b*t)) (j : plane rev J Y = (b*D,b*t))
    (u : plane rev J Q = root D t b s) : plane rev H P = leaf D t φ b s := by
  have l := m.sections _ _ (source_spec E (G.f Q))
  have r := m.sections _ _ (source_spec E (G.f Y))
  rw [u] at l
  rw [j] at r
  rw [shifted a,show ∀ A B : Point, plane rev H (X + (A-B)) =
        plane rev H X + (plane rev H A - plane rev H B) by
      intros; ext <;> simp [plane,line,excess] <;> ring]
  rw [l,r,i]
  ext <;> simp [inLeaf,leaf,root] <;> ring

theorem meets (m : Turns E G H J rev φ) (h : Valid D t φ)
    (e : E.f P = (shuttle E G X Y).f Q)
    (i : plane rev H X = (b*D,b*t)) (j : plane rev J Y = (b*D,b*t))
    (l : plane rev H P = root D t a r) (v : plane rev J Q = root D t b s)
    (w : 0 ≤ r) (z : 0 ≤ s) : a = b ∧ r = 0 ∧ s = 0 :=
  separate h w z (l.symm.trans (shifted_section m e i j v))

#print axioms meets
end TriangleTree.Book.Jacket.HingeTurn
