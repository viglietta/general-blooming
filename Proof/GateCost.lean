import GateShape
import SolverShellShiftFlags
import CompileCounts
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

abbrev Index (s : X → Word) (i : ∀ x, Fin (n x)) := Count s (fun x => (i x).val)

theorem total (u : Count s n) (w : ∀ x, Fin (n x) → ℕ)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → Count t (fun y => w (v y) (i y))) :
    Count s (fun x => ∑ i, w x i) :=
  Count.finSum w u (k (Y:=Σ x, Fin (n x)) Sigma.fst (fun p => p.2) (Computes.outer s (Computes.num (n:=n)))
    (Computes.inner s (Computes.num (n:=n))))

theorem amount (u : Count s n) (p : ∀ x, Fin (n x) → Prop) [∀ x, DecidablePred (p x)]
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → Flag t (fun y => p (v y) (i y))) :
    Count s (fun x => (Finset.univ.filter (p x)).card) := by
  have h := total u (fun x i => if p x i then 1 else 0)
    (fun v i a b => (k v i a b).one)
  exact h.change fun x => by simp [Finset.sum_boole]

theorem every (u : Count s n) (p : ∀ x, Fin (n x) → Prop)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → Flag t (fun y => p (v y) (i y))) :
    Flag s (fun x => ∀ i, p x i) := by
  have h := amount u (fun x i => ¬p x i) (fun v i a b => (k v i a b).neg)
  exact (Flag.eq h (Count.const s 0)).iff fun x => by simp [Finset.filter_eq_empty_iff]

theorem someAt (u : Count s n) (p : ∀ x, Fin (n x) → Prop)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → Flag t (fun y => p (v y) (i y))) :
    Flag s (fun x => ∃ i, p x i) :=
  (every u (fun x i => ¬ p x i) (fun v i a b => (k v i a b).neg)).neg.iff fun _ => by simp

theorem indices {i j : ∀ x, Fin (n x)} (a : Index s i) (b : Index s j) :
    Flag s (fun x => i x = j x) :=
  (Flag.eq a b).iff fun _ => Fin.ext_iff.symm

theorem implies {p q : X → Prop} (a : Flag s p) (b : Flag s q) :
    Flag s (fun x => p x → q x) :=
  (a.neg.either b).iff fun _ => by tauto

theorem words {u v : X → Word} (a : Computes s u) (b : Computes s v) :
    Flag s (fun x => u x = v x) := by
  obtain ⟨f,h,c⟩ := a
  obtain ⟨g,r,e⟩ := b
  exact Flag.ofTest ⟨_,Bridge.GateInit.eq_poly h r,fun x => by rw [c,e]⟩

end ContinuousBlooming.Drawings.Integer.Gate
end
