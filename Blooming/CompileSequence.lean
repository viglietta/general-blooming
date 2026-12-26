import CompileSerial

namespace FiniteDrawing.Compile.Serial
open Complexity Bridge.Emit

def gather (f : ℕ → Word) (n : ℕ) := (List.range n).flatMap f

theorem gather_succ (f : ℕ → Word) (n : ℕ) :
    gather f (n+1) = gather f n ++ f n := by
  simp [gather,List.range_succ]

theorem gather_block (f g : ℕ → Word) (m n : ℕ)
    (h : ∀ i, i < n → f (m+i) = g i) :
    gather f (m+n) = gather f m ++ gather g n := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [← Nat.add_assoc,gather_succ,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n),gather_succ,List.append_assoc]

theorem split_gather (f g h : ℕ → Word) (a b : ℕ) (p q r : Word)
    (hp : f 0 = p) (hg : ∀ i, i < a → f (1+i) = g i) (hq : f (1+a) = q)
    (hh : ∀ i, i < b → f (1+a+1+i) = h i) (hr : f (1+a+1+b) = r) :
    gather f (1+a+1+b+1) = p ++ gather g a ++ q ++ gather h b ++ r := by
  rw [gather_succ,hr,gather_block f h _ _ hh,gather_succ,hq,gather_block f g _ _ hg,
    show gather f 1 = p by simp [gather,hp]]

#print axioms split_gather
end FiniteDrawing.Compile.Serial
