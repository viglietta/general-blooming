import SolverSampleShellSigned
import SolverSampleShellFrame
import PolygonOrthoBasis

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Grid
open SaddlePolygon.Ortho
variable {n : ℕ} {A : Polygon n} {u : Fin (n+1)} {d : Bool}

def orient (b : Bool) (P : Point) : Point := (P.1,P.2.1,sign b*P.2.2)

def insert (E : Placement) (b : Bool) : Placement where
  f P := E.f (orient b P)
  cont := E.cont.comp (show Continuous (orient b) by unfold orient; fun_prop)
  rigid P Q := by
    rw [E.rigid]
    cases b <;> simp [sqDist,orient,sign]; ring
  affine P Q t := by
    rw [← E.affine]
    apply congrArg E.f
    simp only [orient,mix3,Prod.mk.injEq]
    exact ⟨trivial,trivial,by ring⟩

theorem insert_flat (E : Placement) (b : Bool) (p : XY) :
    (insert E b).f (p.1,p.2,0) = E.f (p.1,p.2,0) := by
  simp [insert,orient]

def reflect (b : Bool) : Iso where
  f p := (sign b*p.1,p.2)
  affine p q u := by simp [mix]; ring
  metric p q := by cases b <;> simp [d2,sign]; ring

structure Aligned (A : Polygon n) (u : Fin (n+1)) (d : Bool) : Prop where
  first : (A.p u).1 = 0
  last : (A.p (u+1)).1 = 0
  inside : 0 ≤ sign d * (A.p (u-1)).1

theorem Aligned.read (a : Aligned A u d) (b : Bool) (P : Point) :
    plane b (A.normal u 0) P = (sign d*P.1,sign b*P.2.2) := by
  refine Prod.ext ?_ rfl
  have h := A.signed u (reflect d) (by simp [reflect,a.first]) (by simp [reflect,a.last])
    a.inside (P.1,P.2.1)
  apply Eq.trans _ h
  simp only [plane,line,excess,Side.slack]
  ring

theorem inserted (F : Slice) (b : Bool) (p : XY) :
    (insert F.place b).f (F.front p) = F.space p :=
  (insert_flat F.place b (F.chart.f p)).trans (F.place_front p)

theorem inserted_read (F : Slice) (b : Bool) (P : Point) :
    F.frame.basis ((insert F.place b).f P) = (P.1,sign b*P.2.2,P.2.1) :=
  Homeomorph.apply_symm_apply _ _

#print axioms Aligned.read
#print axioms inserted_read
end Grid
end TriangleTree.Book.Jacket
