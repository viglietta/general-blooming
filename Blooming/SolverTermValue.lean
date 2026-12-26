import SolverTermRead
import SolverReadLiteral
import SolverCircuitBound
import SolverIntFamily

namespace Bridge.Workspace.ReadTerm
open LeanCanny LeanCanny.ETR Complexity ConvexUnfolding GateInit
open Emit (ones)

def rhs (t : Term) := if tag t < 2 then Term.const 0 else arg true t

def atom (z : ℕ → ℤ) : Term → ℤ
  | .const a => a
  | .var j => z j
  | _ => 0

def productGate (t : Term) : Bool := decide (tag t = 3)

theorem rhs_ready (t : Term) {n} (h : Ready t (n+1)) : Ready (rhs t) n := by
  unfold rhs
  split
  · exact .inl (by decide)
  · exact ready_arg _ _ h

theorem value (z : ℕ → ℤ) (n : ℕ) (t : Term) (h : Ready t n) :
    Circuit.eval (atom z) (arg false) rhs productGate n t = t.eval z := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp [Ready,tag,Term.toData,Data.cons_size,Data.size_empty] at h <;> rfl
  | succ n ih =>
    rw [Circuit.eval,ih _ (ready_arg _ _ h),ih _ (rhs_ready t h)]
    cases t <;> simp [rhs,arg,productGate,tag,Term.eval]

variable {X : Type} (s : X → Word) (z : X → ℕ → ℤ)
def tape (u : X × Term) := pairWords (s u.1) u.2.toData.toBits
def go (a : Term → Term) (u : X × Term) := (u.1,a u.2)

theorem value_pair (x : X) (n : ℕ) (t : Term) :
    Circuit.eval (fun u : X × Term => atom (z u.1) u.2) (go (arg false)) (go rhs)
      (fun u => productGate u.2) n (x,t) =
    Circuit.eval (atom (z x)) (arg false) rhs productGate n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [Circuit.eval,go,ih]

variable {s z} {p : X → Term}

theorem atom_space (h : Space s (fun x => (p x).toData.toBits)) (hz : IntFamily s z) :
    ExactInt s (fun x => atom (z x) (p x)) := by
  have a := (h.childData 1).readInt
  have b := hz.get (index_space h)
  have t := tag_space h
  apply (ExactInt.cond (t.eq_bit (Short.const s 0)) a
    (ExactInt.cond (t.eq_bit (Short.const s 1)) b (ExactInt.const s 0))).change
  intro x
  cases p x <;> simp [atom,tag,Term.toData,Data.asList]

theorem rhs_space (h : Space s (fun x => (p x).toData.toBits)) :
    Space s (fun x => (rhs (p x)).toData.toBits) := by
  apply (((tag_space h).lt_bit (Short.const s 2)).cond
    (Space.poly (const_poly (Term.const 0).toData.toBits)) (arg_space h true)).change
  intro x
  cases p x <;> simp [rhs,tag]

theorem term_space (h : Space s (fun x => (p x).toData.toBits)) (hz : IntFamily s z) :
    ExactInt s (fun x => (p x).eval (z x)) := by
  have ctx : Space (tape s) (fun u => pairWords (s u.1) u.2.toData.toBits) := Space.id _
  have a := atom_space (p:=Prod.snd) ctx.sndField (z:=fun u => z u.1)
    (hz.lift Prod.fst ctx.fstField)
  have l := ctx.fstField.pair (arg_space (p:=Prod.snd) ctx.sndField false)
  have r := ctx.fstField.pair (rhs_space (p:=Prod.snd) ctx.sndField)
  have g := (tag_space (p:=Prod.snd) ctx.sndField).eq_bit (Short.const _ 3)
  let start (x : X) := (x,p x)
  let depth (x : X) := (p x).toData.size
  let pad := (Term.const 0).toData.size
  have boot : Space s (fun x => tape s (start x)) := (Space.id s).pair h
  have hd : Space s (fun x => ones (depth x)) :=
    h.unaryLength.change fun x => by rw [Data.length_toBits]
  let P (x : X) (n : ℕ) (u : X × Term) :=
    Ready u.2 n ∧ u.1 = x ∧ u.2.toData.size ≤ depth x + pad
  have root (x) : P x (depth x) (start x) := ⟨.inr le_rfl,rfl,Nat.le_add_right _ _⟩
  have bl (x n u) (hu : P x (n+1) u) : P x n (go (arg false) u) :=
    ⟨ready_arg _ _ hu.1,hu.2.1,(arg_size _ _).trans hu.2.2⟩
  have br (x n u) (hu : P x (n+1) u) : P x n (go rhs u) := by
    refine ⟨rhs_ready _ hu.1,hu.2.1,?_⟩
    change (rhs u.2).toData.size ≤ _
    unfold rhs
    split
    · exact Nat.le_add_left _ _
    · exact (arg_size _ _).trans hu.2.2
  obtain ⟨c,k,len⟩ := boot.length
  have res := Circuit.exactIntWith (tape s) (fun u => atom (z u.1) u.2)
    (go (arg false)) (go rhs) (fun u => productGate u.2) a l r g
    start depth boot hd P root bl br
    ((PolynomialBound.power c k).add (PolynomialBound.constant pad)) (by
      intro x n u hu
      have upper := len x
      have sub := hu.2.2
      simp only [tape,start,pairWords_length,Data.length_toBits,hu.2.1,depth] at upper sub ⊢
      omega)
  exact res.change fun x => (value_pair z x _ _).trans (value _ _ _ (Or.inr le_rfl))

#print axioms term_space
end Bridge.Workspace.ReadTerm
