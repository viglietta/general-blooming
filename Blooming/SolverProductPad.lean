import SolverShellShiftCount

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

open Bridge.SourceSpace

def pad (w : Word) (b : ℕ) := pairWords w (ones (b - (2*w.length+1)))

theorem pad_length {w : Word} {b : ℕ} (h : 2*w.length+1 ≤ b) :
    (pad w b).length = b := by
  rw [pad,pairWords_length,ones_length]
  omega

def next (u : Word → Word) (v : Word) :=
  (pad (u (firstWord v)) v.length).take v.length

theorem next_ok (u : Word → Word) (w : Word) {b : ℕ} (a : 2*w.length+1 ≤ b)
    (e : 2*(u w).length+1 ≤ b) :
    next u (pad w b) = pad (u w) b := by
  rw [next,pad_length a,show firstWord (pad w b) = w from firstWord_pair _ _,
    List.take_of_length_le (pad_length e).le]

variable {X : Type} {s w : X → Word} {n : X → ℕ}
theorem length (h : Computes s w) : Count s (fun x => (w x).length) := by
  obtain ⟨f,p,r⟩ := h
  exact ⟨_,repeat_poly true p,fun x => by rw [r]; rfl⟩

theorem pad_time (a : Computes s w) (b : Count s n) :
    Computes s (fun x => pad (w x) (n x)) := by
  have c := ((Count.const s 2).mul (length a)).add (Count.const s 1)
  exact a.pair (b.sub c)

theorem loop_time {u : Word → Word} (t : PolyTime u) (a : Computes s w) (b : Count s n) :
    Computes s (fun x => iter (next u) (n x) (w x)) := by
  have calcPad := pad_time (s:=id) (w:=fun w => u (firstWord w))
    ⟨_,t.comp firstWord_polyTime,fun _ => rfl⟩ (length (Computes.source id))
  obtain ⟨f,p,r⟩ := calcPad
  have run : PolyTime (next u) := by
    apply polyTime_congr _ (take_poly p polyTime_id)
    intro v
    rw [show f v = _ from r v]
    rfl
  have safe := iterateWord_polyTime_of_nonexpanding _ run (fun v => by simp [next])
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  exact ⟨_,iterateWith_polyTime _ i j safe hi hj,fun x => by
    rw [iterateWith,ei,ej,ones_length]⟩

#print axioms loop_time
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
