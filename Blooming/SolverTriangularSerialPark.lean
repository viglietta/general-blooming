import SolverTriangularSerialProbe

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open SaddleMount

def role : Option Band → ℕ
  | none => 0
  | some b => if b.lo = -4 ∧ b.hi ≠ 4 then 1 else if b.lo = -1 then 2 else 0

variable {E : Type}

def witness (g : Gate E) (f : E → Prop) (k : ℕ) := ∃ i, role (g.band i) = k ∧ f i

private theorem head_both (a b c : E) (i : E) :
    role ((Gate.both a b c).band i) = (if i = a then 1 else 0) := by
  simp only [Gate.band]
  split_ifs <;> norm_num [role]

private theorem head_any (a b c : E) (i : E) :
    role ((Gate.any a b c).band i) = (if i = a then 1 else if i = b then 2 else 0) := by
  simp only [Gate.band]
  split_ifs <;> norm_num [role]

private theorem head_unary (a : E) (i : E) : role ((Gate.unary a).band i) = 0 := by
  simp only [Gate.band]
  split_ifs <;> norm_num [role,full]

theorem parking (g : Gate E) (f : E → Prop) (hg : g.simple) :
    g.park f =
      if witness g f 1 then -2 else if witness g f 2 then 0
      else if witness g (fun _ => True) 1 then 2 else 0 := by
  cases g with
  | idle => simp [Gate.park,witness,Gate.band,role]
  | unary a => simp [Gate.park,witness,head_unary]
  | both a b c =>
    have eq (p : E → Prop) : witness (.both a b c) p 1 ↔ p a := by
      simp [witness,head_both]
    have ne : ¬ witness (.both a b c) f 2 := by
      simp [witness,head_both,ite_eq_iff]
    simp [eq,ne,Gate.park]
  | any a b c =>
    have r : b ≠ a := (show a ≠ b ∧ a ≠ c ∧ b ≠ c from hg).1.symm
    have eq (p : E → Prop) : witness (.any a b c) p 1 ↔ p a := by
      simp [witness,head_any,ite_eq_iff]
    have mid : witness (.any a b c) f 2 ↔ f b := by
      constructor
      · rintro ⟨i,t,u⟩
        rw [head_any] at t
        split_ifs at t <;> first | contradiction | subst i; assumption
      · exact fun t => ⟨b,by simp [head_any,r],t⟩
    simp [Gate.park,eq,mid]

#print axioms parking
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
