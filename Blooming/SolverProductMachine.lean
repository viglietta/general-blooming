import SolverProductRound
import SolverProductReduce
import SolverProductPad

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList encodeList_length pairWords_ne_nil
  dropWord dropWord_polyTime dropWord_spec)
open SectionF.RegisteredIteration
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section
namespace Balanced

variable {A : Type} {c : A → Word} {m : A → A → A} {k : ℕ} {u : Word → Word}

theorem fit (l : List A) : (pack c l).length ≤ budget c k l := by
  cases l with
  | nil => simp [pack,encodeList]
  | cons a l => exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem simulate (small : Small c m k) (eq : ∀ l, u (pack c l) = pack c (pairs m l))
    (b i : ℕ) (l : List A) (bound : 2*budget c k l+1 ≤ b) :
    iter (next u) i (pad (pack c l) b) = pad (pack c (shrink m i l)) b := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    have ok : 2*budget c k (pairs m l)+1 ≤ b :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (small.spend l)) _) bound
    have left := fit (c:=c) (k:=k) l
    have right := fit (c:=c) (k:=k) (pairs m l)
    rw [iter_succ,next_ok u _ (by omega) (by rw [eq]; omega),eq,ih _ ok,shrink]

variable {X : Type} {s : X → Word} {l : X → List A}

theorem power {n : X → ℕ} (h : Count s n) (d : ℕ) : Count s (fun x => n x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using Count.const s 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem reduce (localStep : Local c m) (small : Small c m k)
    (input : Computes s (fun x => pack c (l x))) :
    Computes s (fun x => pack c (shrink m (l x).length (l x))) := by
  obtain ⟨u,fast,eq⟩ := localStep.round
  have cnt : Count s (fun x => (l x).length) := by
    apply (input.map size_poly).change
    intro x
    rw [pack,size_spec,List.length_map]
  have cost : Count s (fun x => 2*budget c k (l x) + 1) :=
    ((Count.const s 2).mul ((length input).mul (power cnt (2*k)))).add (Count.const s 1)
  apply ((loop_time fast (pad_time input cost) cnt).map firstWord_polyTime).change
  intro x
  rw [simulate small eq _ _ _ le_rfl,pad,firstWord_pair]

theorem output (localStep : Local c m) (small : Small c m k) (one : A)
    (input : Computes s (fun x => pack c (l x))) :
    Computes s (fun x => c ((shrink m (l x).length (l x)).headD one)) := by
  have a := reduce localStep small input
  have e := a.combine (Computes.const s []) (fun x y => [decide (x = y)]) eq_poly
  apply (e.choose (Computes.const s (c one)) (a.map firstWord_polyTime)).change
  intro x
  generalize shrink m (l x).length (l x) = r
  cases r <;> simp [pack,encodeList,pairWords_ne_nil]

#print axioms output
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
