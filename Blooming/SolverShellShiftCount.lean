import SolverShellShiftSeries

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Compile (unary_product)
open FiniteDrawing.Compile.Indexed (ones_add)
set_option maxHeartbeats 300000

abbrev Count {X : Type} (s : X → Word) (n : X → ℕ) := Computes s (fun x => ones (n x))

variable {X : Type} {s : X → Word} {n m : X → ℕ} {f : X → ℝ}

namespace Count
theorem const (s : X → Word) (n : ℕ) : Count s (fun _ => n) := Computes.const s _
theorem index (s : X → Word) : Count (Scalar.indexed s) (fun y => y.2) :=
  Computes.inner (A:=fun _ => ℕ) s (fun _ => ones)

theorem add (a : Count s n) (b : Count s m) : Count s (fun x => n x + m x) :=
  (a.cat b).change fun _ => ones_add _ _

theorem sub (a : Count s n) (b : Count s m) : Count s (fun x => n x - m x) := by
  apply (a.combine b (fun u v => u.drop v.length) drop_poly).change
  intro x
  simp only [ones,List.length_replicate,List.drop_replicate]

theorem mul (a : Count s n) (b : Count s m) : Count s (fun x => n x * m x) := by
  obtain ⟨u,p,e⟩ := a
  obtain ⟨v,q,d⟩ := b
  let i := fun w => (u w).length
  let j := fun w => (v w).length
  have z := unary_product (f:=i) (g:=j) (repeat_poly true p) (repeat_poly true q)
  refine ⟨_,z,fun x => ?_⟩
  simp only [i,j,e,d,ones_length]
end Count

namespace Scalar
theorem outer (a : Scalar s f) : Scalar (indexed s) (fun y => f y.1) :=
  a.lift Sigma.fst (Computes.outer (A:=fun _ => ℕ) s (fun _ => ones))

private theorem sum_const_one (n : ℕ) : ((List.range n).map (fun _ => (1:ℝ))).sum = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp

theorem natural (h : Count s n) : Scalar s (fun x => (n x : ℝ)) :=
  (range_sum h (fun _ _ => 1) (one _)).change fun _ => sum_const_one _

private theorem prod_const (n : ℕ) (c : ℝ) :
    ((List.range n).map (fun _ => c)).prod = c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih,pow_succ]
    simp

theorem power (a : Scalar s f) (h : Count s n) : Scalar s (fun x => f x ^ n x) :=
  (range_prod h (fun x _ => f x) a.outer).change fun _ => prod_const _ _

#print axioms natural
#print axioms power
end Scalar
end FreeNet.Distributed.Twelve.ShellScale.Code
