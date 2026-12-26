import SolverContactRadiusInput
import SolverAddressTrace

namespace Bridge.Workspace.Param.Address.Layered
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query}
    {d : ∀ x, SweepData (r x)} {v : X → ℕ}

theorem ports (a : Input s r d) (hv : Short s v) (ok : ∀ x, Active (d x) (v x)) (side : Bool) :
    Nonempty (LevelCode s (fun x => (trace (d x) (v x)).edge side)) ∧
      VectorRead s (n:=fun x => (r x).n) (fun x => (trace (d x) (v x)).port side) := by
  let good x := Classical.choose (ok x).2
  let b x := ValidBand.span (good x)
  let j (x : X) : usedTags (r x).P (r x).h (d x).M (d x).N (d x).g (BandChoice.point (b x)) :=
    ⟨digit (d x) (v x),Classical.choose_spec (ok x).2⟩
  let u x := piece BandChoice.point BandChoice.point_mem (d x).atlas (r x).compact (b x)
  let J x := (interiorEquiv _ _ _ _ _ _).symm (j x)
  have step (x : X) : trace (d x) (v x) = (u x).track (J x) := by
    unfold trace recover
    rw [dite_eq_left (ok x)]
    rfl
  obtain ⟨⟨L⟩,⟨R⟩,_⟩ := band_levels a hv good
  constructor
  · simp only [step]
    cases side
    · exact ⟨L⟩
    · exact ⟨R⟩
  · intro Y t x i ctx hi
    simp only [step]
    have digitRead := (nodeFields_space a.dim a.coords a.bound hv).2.2
    have hj : Short t (fun y => ((J (x y)).val (i y)).val) :=
      tag_access (n:=fun x => (r x).n) (g:=fun x => (d x).g) a.params a.coords a.axes digitRead x i ctx hi
    have A := a.lift x ctx
    exact endpoint_read (i:=i) (j:=fun y => J (x y)) (fun y => u (x y))
      A.params A.coords A.axes hi hj (L.lift x ctx) (R.lift x ctx) side

theorem pinned_level (a : Input s r d) {z : ∀ x, Fin (r x).n → ℝ}
    (hz : VectorRead s z) (mem : ∀ x, z x ∈ surface (r x))
    (cut : ∀ x, (d x).q.eval (altitude (r x) (z x)) = 0) :
    Nonempty (LevelCode s (fun x => altitude (r x) (z x))) := by
  have roots : RootList s (fun x => (d x).q) (fun x => (d x).D) :=
    ⟨a.cuts,a.bound,fun x => (d x).atlas.nonzero,fun x => (d x).le⟩
  let f x t := z x ∈ fiber (surface (r x)) (altitude (r x)) t
  have test : RootTest s (fun x => (d x).q) f := by
    intro Y u x t ctx A _
    exact a.test x (fun y => z (x y)) ctx
      (fun y i e hi => hz (x ∘ y) i (ctx.lift y e) hi) A
  obtain ⟨w,W,e⟩ := roots.pick (f:=f) test
    (fun x => ⟨_,cut x,mem x,rfl⟩)
  have eq : (fun x => altitude (r x) (z x)) = w := funext fun x => (e x).2.2
  rwa [eq]

theorem initial_read (a : Input s r d)
    {z : ∀ x, Fin (r x).n → ℝ}
    (hz : VectorRead s z) (mem : ∀ x, z x ∈ surface (r x))
    (cut : ∀ x, (d x).q.eval (altitude (r x) (z x)) = 0) (b : Bool) :
    EndRead s (r:=r) (fun x => Track.single (altitude (r x)) (mem x)) b := by
  have level := pinned_level a hz mem cut
  cases b <;> exact ⟨level,hz⟩

structure Ready (s : X → Word) (r : X → Query) (d : ∀ x, SweepData (r x)) : Prop
    extends Input s r d where
  first : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).src)
  last : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).dst)

theorem Ready.lift (a : Ready s r d) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) : Ready u (r ∘ x) (fun y => d (x y)) :=
  ⟨a.toInput.lift x ctx,fun y i e hi => a.first (x ∘ y) i (ctx.lift y e) hi,
    fun y i e hi => a.last (x ∘ y) i (ctx.lift y e) hi⟩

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
end Bridge.Workspace.Param.Address.Layered
