import GateCost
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

variable {α : Type} [DecidableEq α] {R : ∀ {Y : Type}, (Y → Word) → (Y → α) → Prop} {F : X → Finset α}

def Bag (s : X → Word) (R : ∀ {Y : Type}, (Y → Word) → (Y → α) → Prop) (F : X → Finset α) :=
  ∃ n : X → ℕ, Count s n ∧ ∃ a : ∀ x, Fin (n x) → α,
    (∀ x, Finset.univ.image (a x) = F x) ∧
    ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → R t (fun y => a (v y) (i y))

namespace Bag
variable (h : Bag s R F)
include h

theorem lift (v : Y → X) (c : Computes t (fun y => s (v y))) :
    Bag t R (fun y => F (v y)) := by
  obtain ⟨n,u,a,e,r⟩ := h
  exact ⟨_,u.lift v c,fun y => a (v y),fun y => e (v y),
    fun z i b p => r (fun x => v (z x)) i (c.lift z b) p⟩

theorem all (p : X → α → Prop)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : Y → α),
      Computes t (fun y => s (v y)) → R t i → Flag t (fun y => p (v y) (i y))) :
    Flag s (fun x => ∀ i ∈ F x, p x i) := by
  obtain ⟨n,u,a,e,r⟩ := h
  apply (every u (fun x i => p x (a x i))
    (fun v i w b => k v _ w (r v i w b))).iff
  intro x
  rw [←e]
  simp

theorem ex (p : X → α → Prop)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : Y → α),
      Computes t (fun y => s (v y)) → R t i → Flag t (fun y => p (v y) (i y))) :
    Flag s (fun x => ∃ i ∈ F x, p x i) :=
  (h.all (fun x i => ¬p x i) (fun v i c d => (k v i c d).neg)).neg.iff fun _ => by simp

end Bag
end ContinuousBlooming.Drawings.Integer.Gate
end
