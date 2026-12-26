import SolverShellShiftChainData
import SolverShellShiftVector

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerSpine
open DividerTree (Support)
open SaddlePolygon (Point)
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {C D : Ω → Chain} {F G : Ω → Form}
  {q : Ω → ℕ} {r : Ω → ℝ}

theorem FormData.meet (u : FormData s F) (v : FormData s G)
    {p : Ω → Point} (h : ∀ x, (F x).val (p x) = 0) (k : ∀ x, (G x).val (p x) = 0)
    (e : ∀ x, (F x).a*(G x).b - (F x).b*(G x).a ≠ 0) : PointData s p := by
  have t := (u.a.mul v.b).sub (u.b.mul v.a)
  constructor
  · apply (((u.b.mul v.c).sub (u.c.mul v.b)).div t).change
    intro x
    symm
    rw [eq_div_iff (e x)]
    have a := h x
    have b := k x
    unfold Form.val at a b
    linear_combination (G x).b*a - (F x).b*b
  · apply (((u.c.mul v.a).sub (u.a.mul v.c)).div t).change
    intro x
    symm
    rw [eq_div_iff (e x)]
    have a := h x
    have b := k x
    unfold Form.val at a b
    linear_combination (F x).a*b - (G x).a*a

namespace ChainData
variable (A : ∀ x, Cuts (C x) (q x)) (B : ∀ x, Cuts (D x) (q x))

theorem onto (h : ChainData s C) (u : Scalar s r) {p : Ω → Point}
    (w : PointData s p) : VectorData s (fun x => (C x).onto (r x) (p x)) := by
  have a := h.reach.neg.mul w.snd
  have b := h.reach.neg.mul w.fst
  exact ⟨a,b,((Scalar.one s).div (u.pow 3)).add ((u.pow 10).mul (a.sub b))⟩

theorem divider (h : ChainData s C) (i : ∀ x, Fin (q x))
    (t : Count s (fun x => (A x).mark (i x))) :
    FormData s (fun x => (A x).divider (i x)) := by
  have l := Count.add t (Count.const s 1)
  exact ⟨(h.gradient _ l).add (h.adjustment t),h.reach.neg,
    (h.entry _ l).neg.sub ((Scalar.one s).div (Scalar.numeral s 2))⟩

theorem rail (h : ChainData s C) (n : Ω → ℕ) (i : ∀ x, Fin ((C x).n+1))
    (t : Count s (fun x => (i x).val)) :
    FormData s (fun x => (A x).line (n x) (.inl (.inl (i x)))) :=
  ⟨(h.gradient _ t).neg,h.reach,h.entry _ t⟩

theorem connector (h : ChainData s C) (n : Ω → ℕ) (i : ∀ x, Fin ((C x).n))
    (t : Count s (fun x => (i x).val)) :
    FormData s (fun x => (A x).line (n x) (.inl (.inr (i x)))) := by
  have g := (h.difference _ t).div (Scalar.numeral s 2)
  exact ⟨(h.gradient _ t).neg.sub g,h.reach,(h.entry _ t).add (g.mul (h.high t))⟩

theorem rim (h : ChainData s C) (n : Ω → ℕ) :
    FormData s (fun x => (A x).line (n x) (.inr (.inl ()))) :=
  ⟨h.rise.neg,h.reach.neg,(h.rise.mul (h.high h.len)).sub h.finish⟩

theorem cut (h : ChainData s C) (n : Ω → ℕ) (i : ∀ x, Fin (q x))
    (t : Count s (fun x => (A x).mark (i x))) (v : Count s (fun x => (i x).val))
    (w : Count s n) : FormData s (fun x => (A x).line (n x) (.inr (.inr (i x)))) := by
  have g := divider A h i t
  have b := Count.isZero (P:=fun x => (i x).val < n x)
    (Count.sub (Count.add v (Count.const s 1)) w)
    (fun x => by omega)
  exact FormData.branch b g g.rev

theorem long (h : ChainData s C) (u : ChainData s D) (p : ∀ x, Support (q x)) :
    FormData s (fun x => test (A x) (B x) (p x) (.inr false)) :=
  ⟨h.span,u.span,(h.span.neg.mul h.low).sub (u.span.mul h.first)⟩

theorem bridge (s : Ω → Word) (p : ∀ x, Support (q x)) :
    FormData s (fun x => test (A x) (B x) (p x) (.inr true)) :=
  ⟨(Scalar.one s).neg,(Scalar.one s).neg,(Scalar.numeral s 17).div (Scalar.numeral s 10)⟩

end ChainData
#print axioms FormData.meet
#print axioms ChainData.cut
end FreeNet.Distributed.Twelve.ShellScale.Code
