import SolverPairedSides

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddlePolygon.Ortho
open DividerSpine (Sheet)
set_option maxHeartbeats 500000

variable (A : Sheet)

theorem next_forward (h : 0 < A.chart.det) (i : A.outline.Vertex) :
    A.number (A.outline.next i) = A.number i + 1 := by
  apply (A.original.polygon.labels A.original.start).injective
  rw [A.original.polygon.labels_next]
  change (A.chart.convert A.outline).labels A.original.start
      (((A.chart.convert A.outline).labels A.original.start).symm (A.chart.start A.outline (A.outline.next i))) =
      (A.chart.convert A.outline).next (((A.chart.convert A.outline).labels A.original.start)
        (((A.chart.convert A.outline).labels A.original.start).symm (A.chart.start A.outline i)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [Chart.start,h,ite_true]
  exact (A.chart.forward A.outline h i).symm

theorem prev_forward (h : 0 < A.chart.det) (i : A.outline.Vertex) :
    A.number (A.outline.prev i) = A.number i - 1 := by
  have e := next_forward A h (A.outline.prev i)
  rw [A.outline.next_prev] at e
  rw [e,add_sub_cancel_right]

theorem prev_reversed (h : A.chart.det < 0) (i : A.outline.Vertex) :
    A.number (A.outline.prev i) = A.number i + 1 := by
  apply (A.original.polygon.labels A.original.start).injective
  rw [A.original.polygon.labels_next]
  change (A.chart.convert A.outline).labels A.original.start
      (((A.chart.convert A.outline).labels A.original.start).symm (A.chart.start A.outline (A.outline.prev i))) =
      (A.chart.convert A.outline).next (((A.chart.convert A.outline).labels A.original.start)
        (((A.chart.convert A.outline).labels A.original.start).symm (A.chart.start A.outline i)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [Chart.start,h.not_gt,ite_false,A.outline.next_prev]
  exact (A.chart.reverse A.outline h i).symm

theorem next_reversed (h : A.chart.det < 0) (i : A.outline.Vertex) :
    A.number (A.outline.next i) = A.number i - 1 := by
  have e := prev_reversed A h (A.outline.next i)
  rw [A.outline.prev_next] at e
  rw [e,add_sub_cancel_right]

variable {Ω : Type} {s : Ω → Word} {C : Ω → Chart}
  {P Q R : Ω → SaddleShell.Side}

theorem polarize (d : ChartData s C)
    (h : SideData s P) (k : SideData s Q)
    (yes : ∀ x, 0 < (C x).det → P x = R x)
    (no : ∀ x, (C x).det < 0 → Q x = R x) : SideData s R := by
  have select (f : SaddleShell.Side → ℝ)
      (u : Scalar s (fun x => f (P x))) (v : Scalar s (fun x => f (Q x))) :
      Scalar s (fun x => f (R x)) := by
    apply (pick_pos d.det (fun x => (C x).regular) u v).change
    intro x
    rcases (C x).regular.lt_or_gt with a|a
    · rw [ite_eq_right a.not_gt,no _ a]
    · rw [ite_eq_left a,yes _ a]
  exact ⟨⟨select SaddleShell.Side.a h.a k.a,select SaddleShell.Side.b h.b k.b⟩,
    select SaddleShell.Side.h h.h k.h,select SaddleShell.Side.shift h.shift k.shift⟩

theorem neighbors {A : Ω → Sheet}
    (d : ChartData s (fun x => (A x).chart))
    (i : ∀ x, (A x).outline.Vertex)
    (L : ∀ x, (A x).original.Edge → SaddleShell.Side)
    (h : SideData s (fun x => L x ((A x).number ((A x).outline.prev (i x)))))
    (k : SideData s (fun x => L x ((A x).number ((A x).outline.next (i x))))) :
    SideData s (fun x => L x ((A x).number (i x) - 1)) ∧
    SideData s (fun x => L x ((A x).number (i x) + 1)) :=
  ⟨polarize d h k (fun x g => congrArg (L x) (prev_forward _ g _))
    (fun x g => congrArg (L x) (next_reversed _ g _)),
   polarize d k h (fun x g => congrArg (L x) (next_forward _ g _))
    (fun x g => congrArg (L x) (prev_reversed _ g _))⟩

#print axioms neighbors
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
