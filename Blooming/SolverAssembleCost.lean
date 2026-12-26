import SolverAssembleSymbols
import SolverShellShiftFlags

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {Ω : Type} {s : Ω → Word} {μ t : Ω → ℝ} {n i : Ω → ℕ} {b : Ω → Bool}
    {A : ∀ x, Plate (μ x) (t x)} {e : ∀ x, Fin (n x) ≃ (A x).Edge}

theorem token_time (k : Count s i) (swing : Computes s (fun x => [b x])) (u v : Bool) :
    Computes s (fun x => token (i x) u v (b x)) :=
  k.pair ((Computes.const s [u]).pair ((Computes.const s [v]).pair swing))

theorem base_time (h : Count s n) (u : Bool) :
    Computes s (fun x => base (n x) u) :=
  encodeMap (fun x (i : Fin (n x)) => token i.val false u false)
    (Computes.range h) (token_time (i:=fun y : Σ x, Fin (n x) => y.2.val)
      (Computes.inner s (Computes.num (n:=n))) (b:=fun _ => false) (Computes.const _ _) false u)

theorem strip_time (k : Count s i) (swing : Computes s (fun x => [b x])) :
    Computes s (fun x => strip (i x) (b x)) :=
  (token_time k swing false false).pair ((token_time k swing false true).pair
    ((token_time k swing true false).pair ((token_time k swing true true).pair (Computes.const _ []))))

abbrev withEdge (s : Ω → Word) (n : Ω → ℕ) := Computes.extend s (Computes.num (n:=n))

structure Inventory (s : Ω → Word) (A : ∀ x, Plate (μ x) (t x))
    (e : ∀ x, Fin (n x) ≃ (A x).Edge) : Prop where
  size : Count s n
  free : Flag (withEdge s n) (fun y => 0 < ((A y.1).K (e y.1 y.2)).shift)
  swing : Flag (withEdge s n) (fun y => (A y.1).fixed ≠ some (e y.1 y.2))

theorem Inventory.rows (h : Inventory s A e) :
    Computes s (fun x => encodeList ((faces (e x)).map (faceWord (e x)))) := by
  have k : Count (withEdge s n) (fun y => y.2.val) := Computes.inner s _
  have r := (strip_time k h.swing.run).pair (Computes.const _ [])
  have q : Computes (withEdge s n) (fun y => strips (e y.1) y.2) := by
    apply (h.free.run.choose r (Computes.const _ [])).change
    intro y
    simp [strips,List.headD]
  have v := Computes.many (fun x => strips (e x)) (Computes.range h.size) q
  apply ((base_time h.size false).pair ((base_time h.size true).pair v)).change
  intro x
  rw [faces,List.map_cons,List.map_cons,encodeList,encodeList,base_front,base_back,pack_strips]

#print axioms Inventory.rows
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
