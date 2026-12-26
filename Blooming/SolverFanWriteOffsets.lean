import SolverFanWritePolygon

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {wrd : Y → Word} {m : X → ℕ} {φ : X → ℝ}

structure PhaseData (s : X → Word) (φ : X → ℝ) : Prop where
  sin : Scalar s (fun x => Real.sin (φ x))
  cos : Scalar s (fun x => Real.cos (φ x))

theorem PhaseData.lift (h : PhaseData s φ) (k : Y → X) (u : Computes wrd (fun y => s (k y))) :
    PhaseData wrd (fun y => φ (k y)) := ⟨h.sin.lift k u,h.cos.lift k u⟩

theorem PhaseData.offset_reader (h : PhaseData s φ) (a : Scalar s μ) :
    Scalar s (fun x => offset (μ x) (φ x)) := by
  have l := (a.pow 10).pow 2
  exact (l.add (l.mul h.cos)).div h.sin

theorem transfer_data {H K U V : X → Side}
    (a : NormalData s H) (b : NormalData s K) (c : NormalData s U) (d : NormalData s V)
    (w : Scalar s μ) (p : PhaseData s φ) :
    Scalar s (fun x => transmitted (μ x) (φ x) (H x) (K x) (U x) (V x)) := by
  have l := p.offset_reader w
  have t := ((w.pow 10).sub (l.mul (a.radial b))).div (read_abs (a.det b))
  exact (l.mul (c.radial d)).add (t.mul (read_abs (c.det d)))

namespace Polygon.Read
variable {P : ∀ x, Polygon (n x)} {Q : ∀ x, Polygon (m x)}
    (a : Polygon.Read s P) (b : Polygon.Read s Q)
    (i : ∀ x, Fin (n x+1)) (j : ∀ x, Fin (m x+1))
    (u : Count s (fun x => (i x).val)) (v : Count s (fun x => (j x).val))

include a u

theorem adjacent (f : Bool) : Count s (fun x => (adj (i x) f).val) := by
  cases f
  · exact Count.prevIndex a.size i u
  exact Count.nextIndex a.size i u

include b v

theorem routed (w : Scalar s μ) (p : PhaseData s φ) (l r f : Bool) :
    Scalar s (fun x => route (P x) (Q x) (i x) (j x) l r (μ x) (φ x) f) :=
  (read_sign s l).mul (transfer_data (a.normal i u (fun _ => 0))
    (a.normal (fun x => adj (i x) (xor r f)) (a.adjacent i u _) (fun _ => 0))
    (b.normal j v (fun _ => 0)) (b.normal (fun x => adj (j x) f)
      (b.adjacent j v f) (fun _ => 0)) w p)

theorem side (w : Scalar s μ) (p : PhaseData s φ) (l r d : Bool)
    (k : ∀ x, Fin (m x+1)) (m₁ : Count s (fun x => (k x).val)) :
    Scalar s (fun x => around (j x)
      (route (P x) (Q x) (i x) (j x) l r (μ x) (φ x)) (sign d * (μ x)^10) (k x)) := by
  have t (f : Bool) := Count.eq m₁ (b.adjacent j v f)
  have y := a.routed b i j u v w p l r
  refine (Scalar.branch (t false) (y false) (Scalar.branch (t true) (y true)
    ((read_sign s d).mul (w.pow 10)))).change ?_
  intro x
  simp only [around,Fin.ext_iff]

omit v in
theorem fan_offsets (w : Scalar s μ) (p : PhaseData s φ) (l : Bool) :
    Scalar (family s (fun x => Fin (m x+1)))
      (fun y => Spread.fan (P y.1) (Q y.1) (i y.1) l (μ y.1) (φ y.1) y.2) := by
  let D := labels (fun x => Fin (m x+1))
  have t := Computes.outer s D
  have e : Count (Computes.extend s D) (fun y => y.2.val) := Computes.inner s D
  have z := Count.const (Computes.extend s D) 0
  have l' := (a.lift Sigma.fst t).side (b.lift Sigma.fst t)
    (fun y => i y.1) (fun _ => 0) (u.weaken D) z (w.lift Sigma.fst t) (p.lift Sigma.fst t)
    l (!l) l (fun y => y.2) e
  have r' := ((read_sign s l).neg.mul (p.offset_reader w)).lift Sigma.fst t
  apply (Scalar.branch (Count.eq e z) r' l').change
  intro y
  simp only [Spread.fan,Fin.ext_iff,Fin.val_zero]

#print axioms fan_offsets
end Polygon.Read
end TriangleTree.Book.Jacket
