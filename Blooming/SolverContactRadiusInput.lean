import SolverAddressMachine
import SolverContactRadiusFiber

namespace Bridge.Workspace.Param.Address.Layered
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query}
    {d : ∀ x, SweepData (r x)} {v : X → ℕ}

structure Input (s : X → Word) (r : X → Query) (d : ∀ x, SweepData (r x)) : Prop
    extends Readable s r d where
  dim : Space s (fun x => ones (r x).n)
  test : FiberTest s (fun x => (r x).n) (fun x => (r x).P) (fun x => (r x).h)

theorem Input.lift (a : Input s r d) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : Input u (r ∘ x) (fun y => d (x y)) := by
  refine ⟨⟨a.width.lift x ctx,a.params.lift x ctx,a.coords.lift x ctx,a.bound.lift x ctx,
    a.cuts.lift x ctx,?_⟩,a.dim.lift x ctx,?_⟩
  · intro Z t y i e hi
    exact a.axes (x ∘ y) i (ctx.lift y e) hi
  · intro Z t y z v e
    exact a.test (x ∘ y) z (ctx.lift y e)

theorem band_space (a : Input s r d) (hv : Short s v) :
    Space s (fun x => [decide (BandOK (d x) (v x))]) := by
  obtain ⟨lo,hi,_⟩ := nodeFields_space a.dim a.coords a.bound hv
  exact validBand_space a.cuts a.bound (fun x => (d x).le)
    (fun x => (d x).atlas.nonzero) lo hi

theorem band_levels (a : Input s r d) (hv : Short s v) (ok : ∀ x, BandOK (d x) (v x)) :
    let b := fun x => ValidBand.span (ok x)
    Nonempty (LevelCode s (fun x => (b x).val.lo)) ∧
    Nonempty (LevelCode s (fun x => (b x).val.hi)) ∧
    Nonempty (LevelCode s (fun x => BandChoice.point (b x))) := by
  intro b
  obtain ⟨l,h,_⟩ := nodeFields_space a.dim a.coords a.bound hv
  have lo := l.change (g:=fun x => (cutIndex (d x).D (d x).q
    ⟨(b x).val.lo,(b x).val.lo_root⟩).val) (fun x => (ValidBand.fields (ok x)).1.symm)
  have hi := h.change (g:=fun x => (cutIndex (d x).D (d x).q
    ⟨(b x).val.hi,(b x).val.hi_root⟩).val) (fun x => (ValidBand.fields (ok x)).2.symm)
  have dp := fun x => (d x).le
  have nz := fun x => (d x).atlas.nonzero
  refine ⟨⟨⟨_,_,_,a.cuts,a.bound,lo,nz,dp,?_⟩⟩,⟨⟨_,_,_,a.cuts,a.bound,hi,nz,dp,?_⟩⟩,
    ⟨LevelCode.interior b a.cuts a.bound dp lo hi⟩⟩
  · intro x
    exact ⟨(b x).val.lo_root,rfl⟩
  · intro x
    exact ⟨(b x).val.hi_root,rfl⟩

theorem live_at_space (a : Input s r d) (hv : Short s v) (ok : ∀ x, BandOK (d x) (v x)) :
    Space s (fun x => [decide (LiveAt (d x) (v x) (ok x))]) := by
  obtain ⟨_,_,⟨V⟩⟩ := band_levels a hv ok
  have tag := (nodeFields_space a.dim a.coords a.bound hv).2.2
  exact used_on_fiber (j:=fun x => digit (d x) (v x))
    (fun x => piece BandChoice.point BandChoice.point_mem (d x).atlas
      (r x).compact (ValidBand.span (ok x))) V a.params a.coords a.axes a.dim a.test tag

theorem active_space (a : Input s r d) (hv : Short s v) :
    Space s (fun x => [decide (Active (d x) (v x))]) := by
  let cond x := BandOK (d x) (v x)
  have test := band_space a hv
  have read := live_at_space (a.lift (Subtype.val (p:=cond)) (Space.id _))
    (hv.pull Subtype.val) (fun y => y.property)
  have right : Space s (fun x => [decide (∃ h : BandOK (d x) (v x), LiveAt (d x) (v x) h)]) := by
    apply (Space.whenTrue (p:=cond) test read).change
    intro x
    by_cases h : BandOK (d x) (v x)
    · simp [cond,h]
    · simp [cond,h]
  apply (((Short.const s 2).le_bit hv).andDecide right).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Active]

#print axioms band_levels
#print axioms active_space
end
end Bridge.Workspace.Param.Address.Layered
