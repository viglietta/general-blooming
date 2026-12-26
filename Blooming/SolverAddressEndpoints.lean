import SolverAddressPort

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open SectionTerms (locus onVector)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query}
    {d : ∀ x, SweepData (r x)} {v : X → ℕ}
    {T : ∀ x, Tracks (d x)}

def surface (r : Query) := locus r.n r.P
def altitude (r : Query) := onVector r.n r.h

theorem pinned_level (a : Input s r d) {z : ∀ x, Fin (r x).n → ℝ}
    (hz : VectorRead s z) (mem : ∀ x, z x ∈ surface (r x))
    (cut : ∀ x, (d x).q.eval (altitude (r x) (z x)) = 0) :
    Nonempty (LevelCode s (fun x => altitude (r x) (z x))) := by
  have roots : RootList s (fun x => (d x).q) (fun x => (d x).D) :=
    ⟨a.cuts,a.bound,fun x => (d x).atlas.nonzero,fun x => (d x).le⟩
  let f x t := z x ∈ fiber (surface (r x)) (altitude (r x)) t
  have test : RootTest s (fun x => (d x).q) f := by
    intro Y u x t ctx A _
    have m := a.lift x ctx
    exact VectorRead.slice (z:=fun y => z (x y)) (fun y i e hi => hz (x ∘ y) i (ctx.lift y e) hi)
      A m.dim m.poly m.height
  obtain ⟨w,W,e⟩ := roots.pick (f:=f) test
    (fun x => ⟨_,cut x,mem x,rfl⟩)
  have eq : (fun x => altitude (r x) (z x)) = w := funext fun x => (e x).2.2
  rwa [eq]

abbrev Arc (r : Query) := Track (surface r) (altitude r)

structure EndRead (s : X → Word) {r : X → Query} (A : ∀ x, Arc (r x)) (b : Bool) : Prop where
  height : Nonempty (LevelCode s (fun x => (A x).edge b))
  vector : VectorRead s (n:=fun x => (r x).n) (fun x => (A x).port b)

theorem EndRead.guard {A B : ∀ x, Arc (r x)} {b : Bool} {p : X → Prop} [DecidablePred p]
    (test : Space s (fun x => [decide (p x)]))
    (base : EndRead s (r:=r) B b)
    (yes : EndRead (fun y : Subtype p => s y.val) (r:=fun y => r y.val)
      (fun y => A y.val) b) (no : ∀ x, ¬p x → A x = B x) :
    EndRead s (r:=r) A b := by
  constructor
  · obtain ⟨L⟩ := base.height
    obtain ⟨R⟩ := yes.height
    have e : (fun x => (A x).edge b) =
        (fun x => if _ : p x then (A x).edge b else (B x).edge b) := by
      funext x
      split
      · rfl
      · rename_i h
        rw [no x h]
    rw [e]
    exact LevelCode.guard (p:=p) L test R
  · intro Y t x i ctx hi
    obtain ⟨L⟩ := base.vector x i ctx hi
    let q y := p (x y)
    let sub (y : Subtype q) : Subtype p := ⟨x y.val,y.property⟩
    obtain ⟨R⟩ := yes.vector sub (fun y => i y.val) (ctx.pull Subtype.val) (hi.pull Subtype.val)
    have e : (fun y => (A (x y)).port b (i y)) = (fun y =>
        if _ : p (x y) then (A (x y)).port b (i y) else (B (x y)).port b (i y)) := by
      funext y
      split
      · rfl
      · rename_i h
        rw [no _ h]
    rw [e]
    exact LevelCode.guard (p:=fun y => p (x y)) L (test.lift x ctx) R

theorem initial_read (a : Input s r d)
    {z : ∀ x, Fin (r x).n → ℝ}
    (hz : VectorRead s z) (mem : ∀ x, z x ∈ surface (r x))
    (cut : ∀ x, (d x).q.eval (altitude (r x) (z x)) = 0) (b : Bool) :
    EndRead s (r:=r) (fun x => Track.single (altitude (r x)) (mem x)) b := by
  have level := pinned_level a hz mem cut
  cases b <;> exact ⟨level,hz⟩

#print axioms pinned_level
#print axioms EndRead.guard
end
end Bridge.Workspace.Param.Address
