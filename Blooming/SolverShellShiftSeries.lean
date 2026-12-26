import SolverShellShiftScalar

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Physical
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open Bridge.Emit (ones range_spec)
set_option maxHeartbeats 300000

namespace Scalar

def frame (o : Op) (a : Formula) : Word :=
  [true,o.1,o.2.1,o.2.2] ++ pairWords a.code []

theorem node_code (o : Op) (a b : Formula) :
    (Formula.node o a b).code = frame o a ++ b.code := by
  simp [Formula.code,frame,pairWords,List.append_assoc]

variable {J : Type}

theorem chain_code (o : Op) (v : J → Formula) (a : Formula) (l : List J) :
    (l.foldr (fun j z => Formula.node o (v j) z) a).code =
    l.flatMap (fun j => frame o (v j)) ++ a.code := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,node_code,ih,List.flatMap_cons,List.append_assoc]

theorem chain_eval (o : Op) (v : J → Formula) (a : Formula) (l : List J)
    (f : J → ℝ) (h : ∀ j, (v j).eval = f j) :
    (l.foldr (fun j z => Formula.node o (v j) z) a).eval =
    l.foldr (fun j z => applyOp (f j) z o) a.eval := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,Formula.eval,h,ih,List.foldr_cons]

variable {X : Type} {s : X → Word} {A : X → Type} {c : ∀ x, A x → Word}
  {l : ∀ x, List (A x)} {f : ∀ x, A x → ℝ} {g : X → ℝ}

theorem chain (o : Op)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Scalar (Computes.extend s c) (fun y => f y.1 y.2)) (z : Scalar s g) :
    Scalar s (fun x => (l x).foldr (fun j t => applyOp (f x j) t o) (g x)) := by
  obtain ⟨v,h,e⟩ := b
  obtain ⟨u,k,d⟩ := z
  refine ⟨fun x => (l x).foldr (fun j t => Formula.node o (v ⟨x,j⟩) t) (u x),?_,?_⟩
  · have t := (Computes.const (Computes.extend s c) [true,o.1,o.2.1,o.2.2]).cat
      (h.pair (Computes.const _ []))
    have w := Computes.many (fun x j => frame o (v ⟨x,j⟩)) a t
    apply (w.cat k).change
    intro x
    exact (chain_code o (fun j => v ⟨x,j⟩) (u x) (l x)).symm
  · intro x
    exact (chain_eval o (fun j => v ⟨x,j⟩) (u x) (l x) (f x) (fun j => e ⟨x,j⟩)).trans
      (congrArg (fun r => (l x).foldr (fun j t => applyOp (f x j) t o) r) (d x))

private theorem as_sum (l : List J) (f : J → ℝ) :
    l.foldr (fun j t => applyOp (f j) t (false,false,false)) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,ih,List.map_cons,List.sum_cons,applyOp]

private theorem as_prod (l : List J) (f : J → ℝ) :
    l.foldr (fun j t => applyOp (f j) t (false,true,false)) 1 = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,ih,List.map_cons,List.prod_cons,applyOp]

theorem list_sum (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Scalar (Computes.extend s c) (fun y => f y.1 y.2)) :
    Scalar s (fun x => ((l x).map (f x)).sum) :=
  (chain (f:=f) (false,false,false) a b (zero s)).change fun _ => as_sum _ _

theorem list_prod (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Scalar (Computes.extend s c) (fun y => f y.1 y.2)) :
    Scalar s (fun x => ((l x).map (f x)).prod) :=
  (chain (f:=f) (false,true,false) a b (one s)).change fun _ => as_prod _ _

abbrev indexed (s : X → Word) := Computes.extend (A:=fun _ => ℕ) s (fun _ => ones)

variable {n : X → ℕ}
theorem range_sum (h : Computes s (fun x => ones (n x))) (F : X → ℕ → ℝ)
    (b : Scalar (indexed s) (fun y => F y.1 y.2)) :
    Scalar s (fun x => ((List.range (n x)).map (F x)).sum) :=
  list_sum (A:=fun _ => ℕ) (c:=fun _ => ones) (l:=fun x => List.range (n x)) (f:=F)
    ((h.map rangeW_polyTime).change fun x => range_spec (n x)) b

theorem range_prod (h : Computes s (fun x => ones (n x))) (F : X → ℕ → ℝ)
    (b : Scalar (indexed s) (fun y => F y.1 y.2)) :
    Scalar s (fun x => ((List.range (n x)).map (F x)).prod) :=
  list_prod (A:=fun _ => ℕ) (c:=fun _ => ones) (l:=fun x => List.range (n x)) (f:=F)
    ((h.map rangeW_polyTime).change fun x => range_spec (n x)) b

#print axioms range_sum
#print axioms range_prod
end Scalar
end FreeNet.Distributed.Twelve.ShellScale.Code
