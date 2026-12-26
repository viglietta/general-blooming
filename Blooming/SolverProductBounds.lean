import SolverProductPair

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

variable {A : Type} (m : A → A → A) (c : A → Word)

theorem half (l : List A) : 2 * (pairs m l).length ≤ l.length+1 := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 => simp [pairs]
  | case3 a b l ih =>
    simp only [pairs,List.length_cons]
    omega

theorem shorter (l : List A) (h : 1 < l.length) :
    (pairs m l).length < l.length ∧ 3 * (pairs m l).length ≤ 2 * l.length := by
  have := half m l
  omega

theorem size (l : List A) : l.length ≤ (pack c l).length := by
  simpa only [pack,List.length_map] using encodeList_length (l.map c)

theorem cons (a : A) (l : List A) :
    (pack c (a::l)).length = 2*(c a).length+1+(pack c l).length :=
  pairWords_length _ _

def Small (c : A → Word) (m : A → A → A) (k : ℕ) :=
  ∀ a b, (c (m a b)).length ≤ k*((c a).length + (c b).length + 1)

variable {m c} {k : ℕ}

theorem Small.grow (h : Small c m k) (l : List A) :
    (pack c (pairs m l)).length ≤ (k+1)*(pack c l).length := by
  induction l using pairs.induct with
  | case1 => simp [pairs,pack,encodeList]
  | case2 a => rw [pairs]; exact Nat.le_mul_of_pos_left _ (by omega)
  | case3 a b l ih =>
    have bd := h a b
    rw [pairs,cons,cons c a,cons c b]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2] at bd ih ⊢
    omega

theorem credit {a b : ℕ} (u : 3*a ≤ 2*b) (k : ℕ) :
    (k+1)*a^(2*k) ≤ b^(2*k) := by
  have sq : 2*a^2 ≤ b^2 := by nlinarith only [Nat.mul_self_le_mul_self u,Nat.zero_le (a*a)]
  have cost : k+1 ≤ 2^k := Nat.lt_two_pow_self
  rw [pow_mul,pow_mul]
  exact (Nat.mul_le_mul_right _ cost).trans (by
    rw [← mul_pow]; exact Nat.pow_le_pow_left sq k)

def budget (c : A → Word) (k : ℕ) (l : List A) :=
  (pack c l).length * l.length ^ (2*k)

theorem Small.spend (h : Small c m k) (l : List A) :
    budget c k (pairs m l) ≤ budget c k l := by
  by_cases enough : 1 < l.length
  · unfold budget
    refine (Nat.mul_le_mul_right _ (h.grow l)).trans ?_
    rw [Nat.mul_comm (k+1),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (credit (shorter m l enough).2 _)
  match l with
  | [] => exact le_rfl
  | [_] => exact le_rfl
  | _::_::_ => simp at enough

#print axioms Small.spend
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
