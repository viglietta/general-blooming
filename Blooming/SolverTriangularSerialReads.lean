import SolverTriangularSerialUses
import SolverTriangularSerialSide

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

namespace Reads
variable {Ω : Type} {s : Ω → Word} {U : Type} {f g : Ω → U}
  {A B : Ω → Type} [∀ x, Layout (A x)] [∀ x, Layout (B x)]

theorem change (h : Reads s f) (e : ∀ x, f x = g x) : Reads s g := (funext e) ▸ h

theorem map {V : Type} (h : Reads s f) (p : U → V) : Reads s (fun x => p (f x)) :=
  fun F => h (F ∘ p)

theorem lift {Y : Type} {t : Y → Word} (h : Reads s f)
    (p : Y → Ω) (a : Computes t (fun y => s (p y))) : Reads t (fun y => f (p y)) :=
  fun F => (h F).lift p a

theorem bit {b : Ω → Bool} (h : Computes s (fun x => [b x])) : Reads s b := by
  intro F
  apply (h.choose (Computes.const _ (F true)) (Computes.const _ (F false))).change
  intro x
  cases b x <;> rfl

theorem sum {v : ∀ x, A x ⊕ B x} (h : Computes s (fun x => code (v x)))
    (d : ∀ x, A x ⊕ B x → U)
    (a : Reads (Computes.extend s (labels A)) (fun y => d y.1 (.inl y.2)))
    (b : Reads (Computes.extend s (labels B)) (fun y => d y.1 (.inr y.2))) :
    Reads s (fun x => d x (v x)) :=
  fun F => readSum (A:=A) (B:=B) (v:=v) h (fun x i => F (d x i)) (a F) (b F)

theorem side {D : Ω → Type} {n : ℕ}
    (e : ∀ x, D x ≃ A x ⊕ Fin n) {v : ∀ x, D x}
    (h : Computes s (fun x => code (e x (v x))))
    (d : ∀ x, D x → U)
    (a : Reads (Computes.extend s (labels A)) (fun y => d y.1 ((e y.1).symm (.inl y.2))))
    (b : ∀ j, Reads s (fun x => d x ((e x).symm (.inr j)))) :
    Reads s (fun x => d x (v x)) := by
  have c : Reads (Computes.extend s (labels (fun _ => Fin n)))
      (fun y => d y.1 ((e y.1).symm (.inr y.2))) := by
    intro F
    exact dispatch (s:=Computes.extend s (labels (fun _ => Fin n))) (i:=fun y => y.2) (Listed.fin (Count.const _ n)) (Computes.inner s _)
      (fun y j => F (d y.1 ((e y.1).symm (.inr j))))
      (fun j => (b j F).weaken _)
  apply (sum (v:=fun x => e x (v x)) h (fun x i => d x ((e x).symm i)) a c).change
  intro x
  rw [Equiv.symm_apply_apply]

#print axioms side
end Reads
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
