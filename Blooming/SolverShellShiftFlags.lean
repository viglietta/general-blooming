import SolverShellShiftTally
import SolverShellShiftChainData
import SolverTriangularSerial

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word} {P Q : Ω → Prop} {n m : Ω → ℕ}
  {A : Ω → Type} [∀ x, Fintype (A x)] [∀ x, Serial.Layout (A x)] [∀ x, SerialTag (A x)]

def Flag (s : Ω → Word) (P : Ω → Prop) := Computes s (fun x => [decide (P x)])

namespace Flag

theorem ofTest [DecidablePred P] (h : Computes s (fun x => [decide (P x)])) :
    Flag s P := by
  unfold Flag
  exact h.change fun x => by by_cases e : P x <;> simp [e]

theorem run [DecidablePred P] (h : Flag s P) : Computes s (fun x => [decide (P x)]) := by
  unfold Flag at h
  exact h.change fun x => by by_cases e : P x <;> simp [e]

theorem lift (h : Flag s P) {Y : Type} {v : Y → Word} (f : Y → Ω)
    (a : Computes v (fun y => s (f y))) : Flag v (fun y => P (f y)) :=
  ofTest (h.run.lift f a)

theorem iff (h : Flag s P) (e : ∀ x, P x ↔ Q x) : Flag s Q :=
  (funext fun x => propext (e x)) ▸ h

theorem yes (s : Ω → Word) : Flag s (fun _ => True) :=
  ofTest ((Computes.const s [true]).change fun _ => by simp)

theorem no (s : Ω → Word) : Flag s (fun _ => False) :=
  ofTest ((Computes.const s [false]).change fun _ => by simp)

theorem neg (h : Flag s P) : Flag s (fun x => ¬ P x) := by
  unfold Flag at *
  exact (h.choose (Computes.const _ [false]) (Computes.const _ [true])).change
    fun x => by by_cases e : P x <;> simp [e,List.headD]

theorem both (h : Flag s P) (k : Flag s Q) : Flag s (fun x => P x ∧ Q x) := by
  unfold Flag at *
  exact (h.choose k (Computes.const _ [false])).change
    fun x => by by_cases e : P x <;> simp [e,List.headD]

theorem either (h : Flag s P) (k : Flag s Q) : Flag s (fun x => P x ∨ Q x) := by
  unfold Flag at *
  exact (h.choose (Computes.const _ [true]) k).change
    fun x => by by_cases e : P x <;> simp [e,List.headD]

theorem lt (a : Count s n) (b : Count s m) : Flag s (fun x => n x < m x) :=
  ofTest (Count.lt a b)

theorem eq (a : Count s n) (b : Count s m) : Flag s (fun x => n x = m x) :=
  ofTest (Count.eq a b)

theorem one [DecidablePred P] (h : Flag s P) :
    Count s (fun x => if P x then 1 else 0) :=
  Count.branch h.run (Count.const _ 1) (Count.const _ 0)

theorem sum (ls : Serial.Listed s A) {F : ∀ x, A x → Prop} [∀ x, DecidablePred (F x)]
    (h : Flag (Computes.extend s (Serial.labels A)) (fun y => F y.1 y.2)) :
    Count s (fun x => ∑ i, if F x i then 1 else 0) :=
  Count.many (c:=Serial.labels A) (l:=fun x => Serial.list (A x))
    (fun x i => if F x i then 1 else 0) ls.words
    (fun _ => Serial.nodup _) (fun _ => Serial.total) h.one

theorem absent (ls : Serial.Listed s A) {F : ∀ x, A x → Prop}
    (h : Flag (Computes.extend s (Serial.labels A)) (fun y => F y.1 y.2)) :
    Flag s (fun x => ∀ i, ¬ F x i) := by
  apply (eq (sum ls (F:=F) h) (Count.const s 0)).iff
  intro x
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,forall_const]
  simp

#print axioms absent
end Flag
end FreeNet.Distributed.Twelve.ShellScale.Code
