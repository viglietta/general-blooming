import SolverRelaySamples

namespace Bridge.Workspace.Relay
open FiniteDrawing.FiniteZero Thom Sweep Set
open Param (Span mid mid_mem)
open Triangular
noncomputable section

variable {X : Type} {D : Data X} {a : Live D} {m : Books D} {d : Sweeps D}
    {q : Poly}

abbrev Line (a : Live D) := Track (region a.val) (height a)

def Carries (m : Books D) (d : Sweeps D) (a : Live D) (u : Line a) :=
  cross d a (u.port false) (u.port true) ∧ ∀ i, Menu.Trace (m a.val.x) (u.port i)

def Sections (m : Books D) (d : Sweeps D) (a : Live D) (q : Poly) :=
  ∀ b : Span q, ∀ x ∈ fiber (region a.val) (height a) (mid b),
    ∃ u : Line a, b.val.Fits u ∧ Carries m d a u ∧
      x ∈ part (region a.val) (height a) u.σ (mid b)

theorem choose_lines (nz : q ≠ 0) (h : Sections m d a q) :
    ∃ (J : Type) (_ : Finite J) (f : J → Line a),
      Coarse.Aligned q f ∧ Coarse.Sampling q f ∧ ∀ i, Carries m d a (f i) := by
  classical
  have : Finite (Band q) := Band.finite nz
  choose T fin sub hit using samples a
  have (v : ℝ) : Finite (T v) := fin v
  let J := (b : Span q) × (T (mid b))
  have get (i : J) := h i.1 i.2.val (sub _ i.2.property)
  choose f fit ok mem using get
  refine ⟨J,inferInstance,f,fun i => ⟨i.1.val,fit i⟩,?_,ok⟩
  intro b lt
  let B : Span q := ⟨b,lt⟩
  have inside : mid B ∈ b.levels := by
    rw [Band.levels,ite_eq_left lt]
    exact mid_mem B
  refine ⟨mid B,inside,?_⟩
  intro x hx
  obtain ⟨y,hy,conn⟩ := hit _ x hx
  let i : J := ⟨B,y,hy⟩
  refine ⟨i,(fit i).level_eq,?_⟩
  unfold part
  rw [connectedComponentIn_eq (mem i)]
  exact conn

#print axioms choose_lines
end
end Bridge.Workspace.Relay
