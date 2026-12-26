import SolverPairedFrames
import DividerMotionOffset

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {L M : Ω → Side} {p u : Ω → ℝ}

structure Normal (s : Ω → Word) (L : Ω → Side) : Prop where
  a : Scalar s (fun x => (L x).a)
  b : Scalar s (fun x => (L x).b)

structure SideData (s : Ω → Word) (L : Ω → Side) : Prop extends Normal s L where
  h : Scalar s (fun x => (L x).h)
  shift : Scalar s (fun x => (L x).shift)

theorem Normal.det (h : Normal s L) (k : Normal s M) :
    Scalar s (fun x => (L x).det (M x)) :=
  (h.a.mul k.b).sub (h.b.mul k.a)

theorem Normal.dot (h : Normal s L) (k : Normal s M) :
    Scalar s (fun x => EndShift.scalar (L x) (M x)) :=
  (h.a.mul k.a).add (h.b.mul k.b)

theorem magnitude (h : Scalar s p) : Scalar s (fun x => |p x|) :=
  (h.pow 2).sqrt.change fun _ => Real.sqrt_sq_eq_abs _

theorem SideData.dx (h : SideData s L) (k : SideData s M) :
    Scalar s (fun x => (L x).dx (M x)) :=
  ((h.shift.mul k.b).sub (h.b.mul k.shift)).div (h.toNormal.det k.toNormal)

theorem SideData.dy (h : SideData s L) (k : SideData s M) :
    Scalar s (fun x => (L x).dy (M x)) :=
  ((h.a.mul k.shift).sub (h.shift.mul k.a)).div (h.toNormal.det k.toNormal)

variable {ι : Ω → Type} {A : ∀ x, ι x → Side} {μ : Ω → ℝ}
  {i j : ∀ x, ι x}

theorem intersection (c : ∀ x, Corner (A x) (μ x) (i x) (j x))
    (pos : ∀ x, 0 < μ x)
    (h : SideData s (fun x => A x (i x))) (k : SideData s (fun x => A x (j x)))
    (r : Scalar s p) :
    PointData s (fun x => ((c x).X (p x),(c x).Y (p x))) := by
  have d := h.toNormal.det k.toNormal
  have ne (x) : (A x (i x)).det (A x (j x)) ≠ 0 :=
    abs_pos.mp ((pos x).trans_le (c x).angle)
  have cx : Scalar s (fun x => (c x).x) := by
    apply (((h.h.mul k.b).sub (h.b.mul k.h)).div d).change
    intro x
    symm
    rw [eq_div_iff (ne x)]
    have e := (c x).first
    have f := (c x).second
    unfold Side.slack at e f
    unfold Side.det
    linear_combination -(A x (j x)).b * e + (A x (i x)).b * f
  have cy : Scalar s (fun x => (c x).y) := by
    apply (((h.a.mul k.h).sub (h.h.mul k.a)).div d).change
    intro x
    symm
    rw [eq_div_iff (ne x)]
    have e := (c x).first
    have f := (c x).second
    unfold Side.slack at e f
    unfold Side.det
    linear_combination (A x (j x)).a * e - (A x (i x)).a * f
  exact ⟨cx.add (r.mul (h.dx k)),cy.add (r.mul (h.dy k))⟩

theorem edge_point (C : ∀ x, Corners (A x) (μ x))
    (pos : ∀ x, 0 < μ x)
    (h : SideData s (fun x => A x (i x)))
    (l : SideData s (fun x => A x ((C x).left (i x))))
    (r : SideData s (fun x => A x ((C x).right (i x))))
    (hu : Scalar s u) (hp : Scalar s p) :
    Spatial s (fun x => (C x).edge (i x) (u x) (p x)) := by
  have a := intersection (A:=A) (fun x => (C x).l (i x)) pos h l hp
  have b := intersection (A:=A) (fun x => (C x).r (i x)) pos h r hp
  have q := (Scalar.one s).sub hu
  exact ⟨(q.mul a.fst).add (hu.mul b.fst),(q.mul a.snd).add (hu.mul b.snd),hp⟩

#print axioms edge_point
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
