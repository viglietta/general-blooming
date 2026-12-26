import SolverAddressEndpoints

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query}
    {d : ∀ x, SweepData (r x)} {v : X → ℕ}

structure Ready (s : X → Word) (r : X → Query) (d : ∀ x, SweepData (r x)) : Prop
    extends Input s r d where
  first : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).src)
  last : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).dst)

theorem Ready.lift (a : Ready s r d) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : Ready u (r ∘ x) (fun y => d (x y)) :=
  ⟨a.toInput.lift x ctx,fun y i e hi => a.first (x ∘ y) i (ctx.lift y e) hi,
    fun y i e hi => a.last (x ∘ y) i (ctx.lift y e) hi⟩

def fallback (r : Query) (v : ℕ) : Arc r :=
  if v = 1 then Track.single _ r.goal else Track.single _ r.start

theorem Ready.default_read (a : Ready s r d) (hv : Short s v) (b : Bool) :
    EndRead s (r:=r) (fun x => fallback (r x) (v x)) b := by
  have l := initial_read a.toInput (z:=fun x => (r x).src) a.first
    (fun x => (r x).start) (fun x => (d x).a) b
  apply EndRead.guard (p:=fun x => v x = 1) (hv.eq_bit (Short.const s 1)) l
  · let p x := v x = 1
    have t := a.lift (Subtype.val (p:=p)) (Space.id _)
    have e : (fun y : Subtype p => fallback (r y.val) (v y.val)) =
        (fun y : Subtype p => Track.single (altitude (r y.val)) (r y.val).goal) := by
      funext y
      exact ite_eq_left y.property
    rw [e]
    exact initial_read t.toInput (z:=fun y => (r y.val).dst) t.last
      (fun y => (r y.val).goal) (fun y => (d y.val).b) b
  · exact fun _ h => ite_eq_right h

theorem Ready.read (a : Ready s r d) (hv : Short s v) (b : Bool) :
    EndRead s (r:=r) (fun x => trace (d x) (v x)) b := by
  let p x := Active (d x) (v x)
  apply EndRead.guard (p:=p) (active_space a.toInput hv) (a.default_read hv b)
  · let sub := @Subtype.val X p
    have t := a.toInput.lift sub (Space.id _)
    have yes := ports t (hv.pull sub) (fun y => y.property) b
    exact ⟨yes.1,yes.2⟩
  · intro x h
    unfold trace recover fallback
    rw [dite_eq_right h]
    split <;> rfl

#print axioms Ready.read
end
end Bridge.Workspace.Param.Address
