import SolverShellShiftBladeCatalog
import SolverShellShiftBladeData

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {r : Ω → ℝ} {J : Ω → Type} {D : ∀ x, Strip (r x) (J x)}
    {j k : ∀ x, J x} {b c : Ω → Bool}

theorem CellData.ahead (a : CellData s D j) (e : CellData s D k)
    (v : Computes s (fun x => [b x])) (w : Computes s (fun x => [c x])) :
    Flag s (fun x => (D x).ahead (j x) (b x) (k x) (c x)) :=
  (a.lt e).either ((a.eq e).both ((Flag.off v).both (Flag.bit w)))

namespace BladeData
variable [∀ x, Serial.Layout (J x)] [∀ x, SerialTag (J x)] (a : BladeData s D)
include a

theorem otherSign : Flag s (fun x => (D x).s = -1) := by
  apply a.sign.neg.iff
  intro x
  have z : ((D x).s-1)*((D x).s+1) = 0 := by nlinarith [(D x).sign]
  rcases mul_eq_zero.mp z with h|h
  · rw [show (D x).s = 1 by linarith only [h]]
    norm_num
  rw [show (D x).s = -1 by linarith only [h]]
  norm_num

theorem precedes (p : Computes s (fun x => Serial.code (j x))) (v : Computes s (fun x => [b x]))
    (q : Computes s (fun x => Serial.code (k x))) (w : Computes s (fun x => [c x])) :
    Flag s (fun x => (D x).precedes (j x) (b x) (k x) (c x)) := by
  have z := a.cell id (Computes.source s) j p
  have y := a.cell id (Computes.source s) k q
  exact (a.sign.both (z.ahead y v w)).either (a.otherSign.both (y.ahead z w v))

theorem pairOrder {u v : ∀ x, J x × Bool}
    (p : Computes s (fun x => Serial.code (u x))) (q : Computes s (fun x => Serial.code (v x))) :
    Flag s (fun x => (D x).prior (.inr (u x)) (.inr (v x))) := by
  change Computes s (fun x => pairWords (Serial.code (u x).1) [(u x).2]) at p
  change Computes s (fun x => pairWords (Serial.code (v x).1) [(v x).2]) at q
  exact a.precedes (j:=fun x => (u x).1) (k:=fun x => (v x).1) p.fst p.snd q.fst q.snd

variable {u v : ∀ x, Strip.Tap (J x)}

omit a [∀ x, SerialTag (J x)] in
private theorem priorInl (p : Computes s (fun x => [b x]))
    (q : Computes s (fun x => Serial.code (v x))) :
    Flag s (fun x => (D x).prior (.inl (b x)) (v x)) := by
  let c := Serial.labels (fun _ : Ω => Bool)
  apply Flag.sumCases (A:=fun _ => Bool) (B:=fun x => J x × Bool) (v:=v) q
    (fun x t => (D x).prior (.inl (b x)) t)
  · have d : Computes (Computes.extend s c) (fun y => [y.2]) := Computes.inner s c
    exact (Flag.off (p.weaken c)).both (Flag.bit d)
  exact Flag.yes _

private theorem priorInr {t : ∀ x, J x × Bool} (p : Computes s (fun x => Serial.code (t x)))
    (q : Computes s (fun x => Serial.code (v x))) :
    Flag s (fun x => (D x).prior (.inr (t x)) (v x)) := by
  let c := Serial.labels (fun x => J x × Bool)
  apply Flag.sumCases (A:=fun _ => Bool) (B:=fun x => J x × Bool) (v:=v) q
    (fun x z => (D x).prior (.inr (t x)) z)
  · exact Flag.no _
  exact (a.lift Sigma.fst (Computes.outer s c)).pairOrder
    (u:=fun y => t y.1) (v:=fun y => y.2) (p.weaken c) (Computes.inner s c)

theorem prior (p : Computes s (fun x => Serial.code (u x)))
    (q : Computes s (fun x => Serial.code (v x))) :
    Flag s (fun x => (D x).prior (u x) (v x)) := by
  let c := Serial.labels (fun _ : Ω => Bool)
  let d := Serial.labels (fun x => J x × Bool)
  apply Flag.sumCases (A:=fun _ => Bool) (B:=fun x => J x × Bool) (v:=u) p
    (fun x z => (D x).prior z (v x))
  · exact priorInl (D:=fun y : Σ _ : Ω, Bool => D y.1) (b:=fun y => y.2) (v:=fun y => v y.1)
      (Computes.inner s c) (q.weaken c)
  exact (a.lift Sigma.fst (Computes.outer s d)).priorInr
    (t:=fun y => y.2) (v:=fun y => v y.1) (Computes.inner s d) (q.weaken d)

#print axioms prior
end BladeData
end FreeNet.Distributed.Twelve.ShellScale.Code
