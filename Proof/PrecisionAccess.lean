import PrecisionWeight

noncomputable section
namespace PairedInteger.Radical.Attached
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge TriangleTree TriangleTree.Book.Attach
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels Listed code)
open Comparisons Comparisons.Pattern Comparisons.Wing

theorem typed {X : Type} {s : X → Word} {E : X → Type} {l m : ∀ x, E x → ℝ}
    (P : ∀ x, E x → Prop) [∀ x i, Decidable (P x i)] (a : Row s l) (b : Row s m) :
    Row s (fun x i => if P x i then l x i else m x i) := by
  convert Row.cut P a b using 1
  funext x i
  by_cases h : P x i <;> simp [h]

section
variable {Ω : Type} {s : Ω → Word} {n k : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)}

structure Access (s : Ω → Word) (G : ∀ x, Incidence (E x) (n x)) : Prop where
  edges : Listed s E
  rank : Count (Computes.extend s (labels E)) (fun y => (G y.1).rank y.2)
  prob : Tame (Computes.extend s (labels E)) (fun y => (G y.1).p y.2)

  bounded : Row s (fun x => (G x).p)


namespace Access
variable (a : Access s G) (h : Count s k)
include a h

theorem weight : Tame s (fun x => mass (G x).p (G x).rank (k x)) :=
  total a.edges (u:=fun x e => if (G x).rank e = k x then (G x).p e else 0)
    (Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.branch (Count.eq a.rank (h.weaken (labels E))) a.prob (Tame.zero _))
    (Row.sum a.edges.card (typed _ a.bounded (Row.const (Tame.zero s))))

theorem initial (f : Ω → ℕ → ℝ)
    (u : Tame (Computes.extend s (labels E)) (fun y => f y.1 ((G y.1).rank y.2)))
    (v : Row s (fun x i => f x ((G x).rank i))) :
    Tame s (fun x => ∑ i ∈ range (k x), mass (G x).p (G x).rank i * f x i) := by
  have t := Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.branch (Count.lt a.rank (h.weaken (labels E))) (a.prob.mul u) (Tame.zero _)
  have b := total a.edges (u:=fun x e =>
    if (G x).rank e < k x then (G x).p e * f x ((G x).rank e) else 0) t
    (Row.sum a.edges.card (typed _ (a.bounded.mul v) (Row.const (Tame.zero s))))
  exact b.change fun x => ((G x).initial_sum _ _).symm

end Access
end

section
variable {Ω : Type} {s : Ω → Word} {n k j : Ω → ℕ}
    {E : Ω → Type} [∀ x, Fintype (E x)] [∀ x, Layout (E x)] [∀ x, SerialTag (E x)]
    {G : ∀ x, Incidence (E x) (n x)} {r z : Ω → ℝ}

namespace Access
variable (a : Access s G) (S : ∀ x, Space (r x) (n x)) (b : ∀ x, z x*z x = 1)
    (u : Tame s r) (v : Tame s z) (h : Count s k)
include a h

theorem speed :
    Tame s (fun x => ((G x).track (S x) (b x)).speed (k x)) := by
  have q := a.initial h (fun _ _ => 1) (Tame.one _) (Row.const (Tame.one _))
  have t : Tame s (fun x => ∑ i ∈ range (k x), mass (G x).p (G x).rank i) :=
    q.change fun _ => by simp only [mul_one]
  exact (Tame.one s).sub (t.div (Tame.numeral s 1001))

theorem time : Tame s (fun x => ((G x).track (S x) (b x)).time (k x)) :=
  (Tame.one s).div (a.speed S b h)

include u v

theorem moment :
    Tame s (fun x => ((G x).track (S x) (b x)).moment (k x)) := by
  have w := Computes.outer s (labels E)
  have q := a.initial h (fun x => interceptAt (r x) (z x))
    (Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.aim (u.lift Sigma.fst w) (v.lift Sigma.fst w) a.rank) (Row.row_aim (n:=fun x => (G x).rank) a.edges u v a.rank)
  exact (Numeric.FreeNet.Distributed.Twelve.ShellScale.Code.Scalar.aim u v (Count.const _ 0)).sub (q.div (Tame.numeral s 1001))

end Access
end

section
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x)))

include h

theorem uniform :
    Tame s (fun x => (Fintype.card (Edge (links (I x))) : ℝ)⁻¹) :=
  ((Tame.one s).div (Tame.tally (edgeList (links_read h)).card)).change
    fun _ => one_div _

theorem rows_read (ord : ∀ x, Serial.Policy (I x)) :
    Access s (fun x => TriangleTree.Book.Attach.rows (I x)) := by
  let t := labels (fun x => Edge (links (I x)))
  have u := h.weaken t
  have v := left_read u (fun y => ord y.1) (e:=fun y => y.2) (Computes.inner s t)
  exact ⟨edgeList (links_read h),
    orderL_read u (i:=fun y => (plan (I y.1)).l y.2) v,
    (uniform h).lift Sigma.fst (Computes.outer s t),Row.const (uniform h)⟩

theorem cols_read : Access s (fun x => cols (I x)) := by
  let t := labels (fun x => Edge (links (I x)))
  have u := h.weaken t
  have v := right_read u (e:=fun y => y.2) (Computes.inner s t)
  exact ⟨edgeList (links_read h),
    orderR_read u (i:=fun y => (plan (I y.1)).r y.2) v,
    (uniform h).lift Sigma.fst (Computes.outer s t),Row.const (uniform h)⟩

end

#print axioms Access.moment
#print axioms rows_read
end PairedInteger.Radical.Attached
end
