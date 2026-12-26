import SolverBoundarySyntaxDefs
import SolverDiffMachine
import SolverResidual
import SolverWalkTape

namespace FiniteDrawing.FiniteZero.Boundary.Syntax
open LeanCanny LeanCanny.ETR

open Complexity Bridge.Workspace Bridge.GateInit ConvexUnfolding SectionE.RegisteredPairMaps
open Bridge.Emit (ones ones_length)

private theorem unary_size (j : ℕ) : (Codec.unary j).size = 2*j + 2 := by
  unfold Codec.unary
  induction j with
  | zero => exact Data.size_empty
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

private theorem add_bits (a b : Term) :
    ((a.add b).toData.toBits).length = a.toData.toBits.length + b.toData.toBits.length + 8 := by
  simp only [Data.length_toBits,Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

theorem total_size (f : ℕ → Term) (n m : ℕ)
    (each : ∀ i < n, (f i).toData.toBits.length ≤ m) :
    (total f n).toData.toBits.length ≤ 10 + n * (m+8) := by
  induction n with
  | zero =>
    rw [total,Data.length_toBits,Nat.zero_mul,Nat.add_zero]
    change (Term.const (Int.ofNat 0)).toData.size ≤ 10
    simp [Term.toData,Codec.integer,Codec.natural,Data.cons_size,unary_size]
  | succ n ih =>
    have a := ih (fun i hi => each i (Nat.lt_succ_of_lt hi))
    have b := each n (Nat.lt_succ_self _)
    rw [total,add_bits,Nat.succ_mul]
    omega

variable {X : Type}

private def input (s : X → Word) (z : X × ℕ) := pairWords (s z.1) (ones z.2)
private def tape (s : X → Word) (f : X → ℕ → Term) (z : X × ℕ) :=
  pairWords (input s z) (total (f z.1) z.2).toData.toBits
private def step (z : X × ℕ) := (z.1,z.2+1)

private theorem iter (x : X) (i : ℕ) : step^[i] (x,0) = (x,i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem total_space {s : X → Word} {f : X → ℕ → Term} {n : X → ℕ}
    (hn : Space s (fun x => ones (n x)))
    (fast : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
      Space u (fun y => s (x y)) → Space u (fun y => ones (i y)) →
      Space u (fun y => (f (x y) (i y)).toData.toBits)) :
    Space s (fun x => (total (f x) (n x)).toData.toBits) := by
  have src : Space (input s) (fun z => pairWords (s z.1) (ones z.2)) := Space.id _
  have one : Space (input s) (fun z => (f z.1 z.2).toData.toBits) :=
    fast Prod.fst src.fstField src.sndField
  have init : Space s (fun x => tape s f (x,0)) :=
    ((Space.id s).pair (.unaryConst s 0)).pair (Space.poly (const_poly (Term.const 0).toData.toBits))
  have advance : Space (tape s f) (fun z => tape s f (step z)) := by
    have a : Space (tape s f) (fun z => pairWords (input s z)
        (total (f z.1) z.2).toData.toBits) := Space.id _
    have b : Space (tape s f) (fun z => pairWords (s z.1) (ones z.2)) := a.fstField
    exact (b.fstField.pair b.sndField.unarySucc).pair
      (Space.addTerm (a:=fun z : X × ℕ => total (f z.1) z.2) (b:=fun z : X × ℕ => f z.1 z.2)
        a.sndField (one.lift id a.fstField))
  obtain ⟨w,hw,e⟩ := Short.ofUnary hn
  obtain ⟨a,b,p⟩ := ((Space.id s).pair hn).length
  obtain ⟨c,d,q⟩ := one.length
  have header := PolynomialBound.power a b
  have each := (PolynomialBound.power c d).comp header
  have size := (((PolynomialBound.constant 2).mul header).add (PolynomialBound.constant 1)).add
    ((PolynomialBound.constant 10).add (header.mul (each.add (PolynomialBound.constant 8))))
  have run := Space.iterate (s:=tape s f) (fun x => (x,0)) step w init advance hw size (by
    intro x i hi
    rw [e] at hi
    rw [iter]
    let L := powerBound a b (s x).length
    have h : 2 * (s x).length + 1 + n x ≤ L := by
      simpa only [pairWords_length,ones_length] using p x
    have bound (j : ℕ) (le : j ≤ n x) : (input s (x,j)).length ≤ L := by
      simp only [input,pairWords_length,ones_length]
      omega
    have terms : ∀ j < i, (f x j).toData.toBits.length ≤ powerBound c d L :=
      fun j hj => (q (x,j)).trans (powerBound_mono c d (bound j (by omega)))
    rw [tape,pairWords_length]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound i hi)) _) ?_
    refine (total_size (f x) i _ terms).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show i ≤ L by omega)) _)
  apply (run.map secondWord_polyTime).change
  intro x
  rw [e,iter,tape,secondWord_pair]

#print axioms total_space

end FiniteDrawing.FiniteZero.Boundary.Syntax
