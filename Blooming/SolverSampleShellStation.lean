import SolverSampleShellUniform
import SolverSampleShellWorld

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Set

structure Station (μ : ℝ) where
  n : ℕ
  M : Profile n μ
  B : Option (Fin (n+1))
  tag : Slot (Fin (n+1))

namespace Station

variable {U V : Station μ} {P Q : Point}

def base (U : Station μ) (P : Point) := U.M.E.f (placed (thickness μ) P)
def atTime (U : Station μ) (P : Point) (u : ℝ) :=
  U.M.E.f (trace U.M.K (thickness μ) P U.tag (1-u))
def contains (U : Station μ) (P : Point) := Part U.M.K U.B μ P U.tag
def arm (U : Station μ) (P : Point) := weight P U.tag

def Beats (U V : Station μ) :=
  ∃ c > 0, ∀ P Q u, U.contains P → V.contains Q → u ∈ Ioc (0:ℝ) 1 →
    c * U.arm P * u ≤ dist (U.atTime P u) (V.atTime Q u)

theorem stationary (h : U.arm P = 0) (u : ℝ) : U.atTime P u = U.base P :=
  congrArg U.M.E.f (weight_zero U.tag h _ _ _)

theorem cont (U : Station μ) : Continuous (fun z : Point × ℝ => U.atTime z.1 z.2) :=
  U.M.E.cont.comp ((trace_cont U.M.K (thickness μ) U.tag).comp
    (continuous_fst.prodMk (continuous_const.sub continuous_snd)))

variable {X : Type*} [TopologicalSpace X] {A : Set X}
  {p q : X → Point}

theorem clearance (h : IsCompact A) (l : Continuous p) (r : Continuous q)
    (a : ∀ x ∈ A, U.contains (p x)) (b : ∀ x ∈ A, V.contains (q x))
    (z : ∀ x ∈ A, U.arm (p x) = 0 → V.arm (q x) = 0 → U.base (p x) ≠ V.base (q x))
    (i : Beats U V) (j : Beats V U) :
    Clearance A (fun x => U.atTime (p x)) (fun x => V.atTime (q x)) := by
  obtain ⟨c,f,s⟩ := i
  obtain ⟨d,g,t⟩ := j
  refine two_speeds h
    (U.cont.comp ((l.comp continuous_fst).prodMk continuous_snd))
    (V.cont.comp ((r.comp continuous_fst).prodMk continuous_snd))
    (l:=fun x => c * U.arm (p x)) (r:=fun x => d * V.arm (q x))
    (continuous_const.mul ((weight_cont U.tag).comp l))
    (continuous_const.mul ((weight_cont V.tag).comp r))
    (fun _ m => mul_nonneg f.le (Part.nonneg (a _ m)))
    (fun _ m => mul_nonneg g.le (Part.nonneg (b _ m))) ?_
    (fun _ m _ k => s _ _ _ (a _ m) (b _ m) k) ?_
  · intro x m e v u _
    have e' := (mul_eq_zero.mp e).resolve_left f.ne'
    have v' := (mul_eq_zero.mp v).resolve_left g.ne'
    rw [stationary e',stationary v']
    exact z _ m e' v'
  intro x m u k
  rw [dist_comm]
  exact t _ _ _ (b _ m) (a _ m) k

#print axioms clearance
end Station
end TriangleTree.Book.Jacket
