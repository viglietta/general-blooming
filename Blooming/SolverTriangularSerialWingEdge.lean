import SolverTriangularSerialWingOrder

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem edgeList (h : Count s n) : Listed s (fun x => Edge (n x)) :=
  (Listed.fin (h.add (Count.const _ 1))).sum
    ((Listed.fin h).sum (Listed.fin (Count.const _ 18)))

theorem edgeCases {e : ∀ x, Edge (n x)} (u : Computes s (fun x => code (e x)))
    (f : ∀ x, Edge (n x) → Word)
    (p : Computes (Computes.extend s (labels (fun x => Small (n x))))
      (fun y => f y.1 (.inl y.2)))
    (q : Computes (Computes.extend s (labels (fun x => Fin (n x))))
      (fun y => f y.1 (.inr (.inl y.2))))
    (r : Computes (Computes.extend s (labels (fun _ => Fin 18)))
      (fun y => f y.1 (.inr (.inr y.2)))) :
    Computes s (fun x => f x (e x)) := by
  let X := fun x => Small (n x)
  let Y := fun x => Fin (n x) ⊕ Fin 18
  let k := fun y : Sigma Y => y.1
  apply Serial.readSum (A:=X) (B:=Y) (v:=e) u f p
  apply Serial.readSum (A:=fun y => Fin (n (k y))) (B:=fun _ => Fin 18)
    (v:=fun y => y.2) (Computes.inner s (labels Y)) (fun y j => f y.1 (.inr j))
  · let t := labels (fun y => Fin (n (k y)))
    exact q.lift (fun z : Σ y : Sigma Y, Fin (n (k y)) => ⟨k z.1,z.2⟩)
      (((Computes.outer s (labels Y)).weaken t).pair (Computes.inner _ t))
  · let t := labels (fun _ : Sigma Y => Fin 18)
    exact r.lift (fun z : Σ _ : Sigma Y, Fin 18 => ⟨k z.1,z.2⟩)
      (((Computes.outer s (labels Y)).weaken t).pair (Computes.inner _ t))

theorem src_read (le : ∀ x, 18 ≤ n x + 1)
    {e : ∀ x, Edge (n x)} (u : Computes s (fun x => code (e x))) :
    Count s (fun x => (src (le x) (e x)).val) :=
  edgeCases (n:=n) (e:=e) u (fun x a => ones (src (le x) a).val)
    (Computes.inner s _) (Computes.inner s _) (Computes.inner s _)

theorem dst_read {e : ∀ x, Edge (n x)} (u : Computes s (fun x => code (e x))) :
    Computes s (fun x => code (dst (e x))) := by
  apply edgeCases (n:=n) (e:=e) u (fun _ a => code (dst a))
  · exact (Computes.const _ [false]).cat (Computes.inner s _)
  · have b : Count (Computes.extend s (labels (fun x => Fin (n x)))) (fun y => y.2.val) :=
      Computes.inner s _
    exact (Computes.const _ [false]).cat (b.add (Count.const _ 1))
  · exact (Computes.const _ [true]).cat (Computes.inner s _)

#print axioms src_read
#print axioms dst_read

end TriangleTree.Comparisons.Wing
