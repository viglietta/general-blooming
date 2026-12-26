import SolverReindexStep

namespace Bridge.Workspace.Rename
open Complexity LeanCanny LeanCanny.ETR
open FiniteDrawing.Compile.Serial (beginNode two two_eq)
open ConvexUnfolding

variable {X : Type} (s : X → Word) (v : X → ℕ → Term)
    (x : X) (n : ℕ) (out : Word)

def emit (p : Term) := (replaceVars (v x) p).toData.toBits

def Consumes (p : Term) :=
  ∀ (l : Stack) (w : Word),
    (code s (x,some p::l,w ++ emit v x p)).length ≤ n →
    Orbit (code s) (tick s v) n (x,l,w ++ emit v x p) out →
    Orbit (code s) (tick s v) n (x,some p::l,w) out

theorem simple (p : Term) (push_ok : ∀ l, push (some p::l) = l)
    (write_ok : ∀ l, write (v x) (some p::l) = emit v x p) :
    Consumes s v x n out p := by
  intro l w h tail
  refine .next ?_ ?_ tail
  · simp only [code,pairWords_length,List.length_append] at h ⊢
    omega
  · simp [tick,push_ok,write_ok]

theorem binary (p q t : Term) (mark : Word) (pos : 1 ≤ mark.length)
    (input : t.toData.toBits = mark ++ p.toData.toBits ++ q.toData.toBits ++ [true])
    (output : emit v x t = mark ++ emit v x p ++ emit v x q ++ [true])
    (push_ok : ∀ l, push (some t::l) = some p :: some q :: none :: l)
    (write_ok : ∀ l, write (v x) (some t::l) = mark)
    (a : Consumes s v x n out p) (b : Consumes s v x n out q) :
    Consumes s v x n out t := by
  intro l w h tail
  have size : Data.empty.toBits.length = 2 := by rw [Data.length_toBits,Data.size_empty]
  simp only [code,pairWords_length,tape_cons,data,input,output,List.length_append,
    List.length_cons,List.length_nil] at h
  have close : Orbit (code s) (tick s v) n
      (x,none::l,((w ++ mark) ++ emit v x p) ++ emit v x q) out := by
    simp only [output,← List.append_assoc] at tail
    refine .next ?_ rfl tail
    simp only [code,pairWords_length,tape_cons,data,size,List.length_append]
    omega
  have right := b (none::l) ((w ++ mark) ++ emit v x p) (by
    simp only [code,pairWords_length,tape_cons,data,size,List.length_append]
    omega) close
  have left := a (some q :: none :: l) (w ++ mark) (by
    simp only [code,pairWords_length,tape_cons,data,size,List.length_append]
    omega) right
  refine .next ?_ ?_ left
  · simp only [code,pairWords_length,tape_cons,data,input,List.length_append,
      List.length_cons,List.length_nil]
    omega
  · simp [tick,push_ok,write_ok]

theorem consume (p : Term) : Consumes s v x n out p := by
  induction p with
  | const z | var z => exact simple s v x n out _ (fun _ => rfl) (fun _ => rfl)
  | add p q a b =>
    exact binary s v x n out p q _ (beginNode 2) (by decide)
      (two_eq 2 p.toData q.toData).symm
      (two_eq 2 (replaceVars (v x) p).toData (replaceVars (v x) q).toData).symm
      (fun _ => rfl) (fun _ => rfl) a b
  | mul p q a b =>
    exact binary s v x n out p q _ (beginNode 3) (by decide)
      (two_eq 3 p.toData q.toData).symm
      (two_eq 3 (replaceVars (v x) p).toData (replaceVars (v x) q).toData).symm
      (fun _ => rfl) (fun _ => rfl) a b

theorem run (p : Term) (bound : 2*(s x).length + 2*p.toData.size +
    (replaceVars (v x) p).toData.size + 4 ≤ n) :
    Orbit (code s) (tick s v) n (x,[some p],[]) (emit v x p) := by
  apply consume s v x n _ p [] []
  · simp only [code,pairWords_length,tape_cons,data,List.length_append,List.length_nil,
      emit,Data.length_toBits,show (tape []).length = 1 from rfl]
    omega
  · refine .done ?_ rfl
    simp only [code,pairWords_length,List.length_append,List.length_nil,emit,
      Data.length_toBits,show (tape []).length = 1 from rfl]
    omega

#print axioms run
end Bridge.Workspace.Rename
