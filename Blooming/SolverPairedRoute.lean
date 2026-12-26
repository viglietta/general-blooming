import SolverPairedProbes
import SolverPairedJoints
import SolverProductApply

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion
open SaddleKin (point)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

private theorem probe_list {A : Type} (f : A → Placement) (l : List A) (P : Point) :
    l.foldl (fun z a => act (probes (f a).f) z) (point P) =
    point (l.foldl (fun z a => (f a).f z) P) := by
  induction l generalizing P with
  | nil => rfl
  | cons a l h => rw [List.foldl_cons,List.foldl_cons,act_probes,h]

variable {Ω : Type} {s : Ω → Word} {p : Ω → Point}

theorem path_read {A : Ω → Type} {l : ∀ x, List (A x)} {c : ∀ x, A x → Word}
    (f : ∀ x, A x → Placement)
    (labels : Computes s (fun x => encodeList ((l x).map (c x))))
    (step : ∀ P, Spatial (Computes.extend s c) P →
      Spatial (Computes.extend s c) (fun y => (f y.1 y.2).f (P y)))
    (v : Spatial s p) :
    Spatial s (fun x => (l x).foldl (fun z a => (f x a).f z) (p x)) := by
  have h := matrix_run (c:=c) (l:=l) (fun x a => probes (f x a).f) labels
    (probes_read (fun y : Sigma A => (f y.1 y.2).f) step) v
  simp only [probe_list] at h
  exact h

variable {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {Z : ∀ x, Scheme (I x)} {J : ∀ x, Tile (I x) → Joint}
  {j : ∀ x, Tile (I x)} {t : Ω → ℝ} {b : Ω → Bool}

structure Route (s : Ω → Word) (Z : ∀ x, Scheme (I x))
    (J : ∀ x, Tile (I x) → Joint) (j : ∀ x, Tile (I x)) : Prop where
  read : ∃ c : ∀ x, Tile (I x) → Word,
    Computes s (fun x => encodeList ((steps (Z x) (j x)).map (c x))) ∧
      JointData (Computes.extend s c) (fun y => J y.1 y.2)

theorem Route.folded (h : Route s Z J j) (v : Spatial s p) :
    Spatial s (fun x => ((Z x).transport (J x) (j x)).f (p x)) := by
  obtain ⟨c,a,d⟩ := h.read
  have q := path_read (c:=c) (l:=fun x => steps (Z x) (j x))
    (fun x i => closeMap (J x i)) a (fun _ w => d.initial w) v
  simp only [start_path]
  exact q

theorem Route.landed (h : Route s Z J j) (v : Spatial s p)
    (ht : Scalar s t) (hb : Computes s (fun x => [b x])) :
    Spatial s (fun x => DividerMotion.run (t x) (b x) 1 ((Z x).list (J x) (j x))
      (((Z x).transport (J x) (j x)).f (p x))) := by
  obtain ⟨c,a,d⟩ := h.read
  have r := ht.lift Sigma.fst (Computes.outer s c)
  have q := path_read (c:=c) (l:=fun x => steps (Z x) (j x))
    (fun x i => lastMap (t x) (b x) (J x i)) a
    (fun _ w => d.terminal r (hb.weaken c) w) v
  simp only [finish_path]
  exact q

#print axioms Route.folded
#print axioms Route.landed
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
