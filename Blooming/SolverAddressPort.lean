import SolverAddressDecode
import SolverAddressMachine

namespace Bridge.Workspace.Param.Address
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

#print axioms ports
end
end Bridge.Workspace.Param.Address
