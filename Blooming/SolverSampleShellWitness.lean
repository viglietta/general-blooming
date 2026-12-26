import ShellCreaseBasis
import SolverSampleShellAlong

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Joint
variable {E G : Placement} {J : Side} {P Q X Y U V : Point}

theorem unique (g : Joint E G H J μ φ b)
    (w : plane b H P = inLeaf φ (plane b J Q).1 (plane b J Q).2)
    (a : E.f X = G.f U) (c : E.f Y = G.f V)
    (s : sqDist P X = sqDist Q U) (d : sqDist P Y = sqDist Q V)
    (n : along J V - along J U ≠ 0) : E.f P = G.f Q := by
  obtain ⟨R,r⟩ := G.onto (E.f P)
  have e := (g.sections _ _ r.symm).symm.trans w
  have k : plane b J R = plane b J Q := by
    have h := congrArg (fun p : ℝ × ℝ => inLeaf φ p.1 p.2) e
    simpa only [reverse_leaf,Prod.mk.eta] using h
  have l : sign b ≠ 0 := by cases b <;> norm_num [sign]
  suffices R = Q by rw [← r,this]
  refine coincide J _ _ U V (neg_inj.mp (Prod.mk.inj k).1)
    (mul_left_cancel₀ l (Prod.mk.inj k).2) ?_ ?_ n
  · rw [← G.rigid,r,← a,E.rigid,s]
  rw [← G.rigid,r,← c,E.rigid,d]

def alongGap (H : Side) (A B : Point) := |along H B - along H A|

theorem segment {P Q : Point} (x : H.slack P.1 P.2.1 0 = 0)
    (y : H.slack Q.1 Q.2.1 0 = 0) (z : P.2.2 = Q.2.2) :
    alongGap H P Q ^ 2 = sqDist P Q := by

  have r : line H P = line H Q := by
    unfold line excess
    unfold Side.slack at x y
    linarith only [x,y]
  rw [alongGap,sq_abs,metric H,r,z]
  ring

theorem width_eq {A B C D : Point}
    (a : E.f A = G.f C) (c : E.f B = G.f D)
    (p : alongGap H A B ^ 2 = sqDist A B)
    (q : alongGap J C D ^ 2 = sqDist C D) :
    alongGap H A B = alongGap J C D := by
  have r : alongGap H A B ^ 2 = alongGap J C D ^ 2 := by
    rw [p,q,← E.rigid,a,c,G.rigid]
  exact le_antisymm (le_of_sq_le_sq r.le (abs_nonneg _))
    (le_of_sq_le_sq r.ge (abs_nonneg _))

theorem relation (H I : Side) (X Y : Point) :
    (along H Y - along H X)*H.det I =
      line I Y - line I X - cosine H I * (line H Y - line H X) := by
  unfold along Side.det line excess cosine
  linear_combination (I.a*(Y.1-X.1)+I.b*(Y.2.1-X.2.1))*H.unit

theorem sign_of_gap {X Y : Point} (a : line H X = 0) (c : line H Y = 0)
    (u : line I X = 0) (v : line I Y < 0) :
    (along H Y - along H X)*H.det I < 0 := by
  rw [relation,a,c,u]
  linarith only [v]

#print axioms unique
#print axioms width_eq
#print axioms sign_of_gap
end Joint
end TriangleTree.Book.Jacket
