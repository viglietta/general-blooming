import LengthBridge
import RatComputePair
import IntegerTriangleHeight

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane TrianglePair
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)

def trailCode := pack instructionCode

theorem boundary_height {k : ℕ} {b : Boundary} (h : (boundaryCode b).length ≤ k) :
    b.Small k := by
  simp only [boundaryCode,ecode,pairWords_length] at h
  exact ⟨v_height (by omega),v_height (by omega),v_height (by omega),v_height (by omega),
    v_height (by omega),v_height (by omega),v_height (by omega),v_height (by omega)⟩

theorem boundary_length {k : ℕ} {b : Boundary} (h : b.Small k) :
    (boundaryCode b).length ≤ 405*k+1012 := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := h
  have aa := v_length a
  have bb := v_length b
  have cc := v_length c
  have dd := v_length d
  have ee := v_length e
  have ff := v_length f
  have gg := v_length g
  have jj := v_length j
  simp only [boundaryCode,ecode,pairWords_length]
  omega

theorem instruction_height {k : ℕ} {x : Request × Bool} (h : (instructionCode x).length ≤ k) :
    x.1.Small k := by
  simp only [instructionCode,requestCode,ecode,pairWords_length] at h
  exact ⟨v_height (by omega),v_height (by omega),v_height (by omega),
    v_height (by omega),v_height (by omega),v_height (by omega)⟩

theorem trail_step_time : Computes
    (fun y : Boundary × (Request × Bool) => pairWords (boundaryCode y.1) (instructionCode y.2))
    (fun y => boundaryCode (trailStep y.1 y.2)) := by
  obtain ⟨u,t,h⟩ := trail_program
  exact ⟨u,t,fun y => h y.1 y.2⟩

theorem trail_eq (b : Boundary) (l : List (Request × Bool)) : l.foldl trailStep b = trail b l := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨v,o⟩ := x
    rw [List.foldl_cons,ih]
    rfl

theorem trail_prefix {b : Boundary} {l : List (Request × Bool)} {N : ℕ}
    (h : 2^l.length ≤ N) (j t : List (Request × Bool)) (eq : l = j ++ t) :
    (boundaryCode (j.foldl trailStep b)).length ≤
      405 * (N^32 * ((boundaryCode b).length + (trailCode l).length + 1)) + 1012 := by
  obtain ⟨_,all⟩ := tail_limit instructionCode j t (k:=(trailCode l).length)
    (by rw [← eq]; exact le_rfl)
  have e : 2^j.length ≤ N := by
    rw [eq,List.length_append] at h
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ t.length)).trans h
  rw [trail_eq]
  apply boundary_length
  apply short_trail e (boundary_height (Nat.le_add_right ..))
  exact fun y hy => (instruction_height (all y hy)).mono (Nat.le_add_left ..)

variable {X : Type} {s : X → Word} {a : X → Boundary} {l : X → List (Request × Bool)}
  {N : X → ℕ}

theorem Tally.power (h : Tally s N) (d : ℕ) : Tally s (fun x => N x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using Tally.const s 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem BoundaryQ.trail (base : BoundaryQ s a) (items : Computes s (fun x => trailCode (l x)))
    (budget : Tally s N) (h : ∀ x, 2^(l x).length ≤ N x) :
    BoundaryQ s (fun x => TrianglePair.trail (a x) (l x)) := by
  have k := ((Tally.length base).add (Tally.length items)).add (Tally.const s 1)
  have cost := ((Tally.const s 405).mul ((budget.power 32).mul k)).add (Tally.const s 1012)
  simp only [← trail_eq]
  exact fold_time (u:=trailStep) (f:=boundaryCode) (g:=instructionCode) (a:=a) (l:=l)
    trail_step_time base items cost (fun x j t e => trail_prefix (h x) j t e)

theorem BoundaryQ.short (base : BoundaryQ s a) (items : Computes s (fun x => trailCode (l x)))
    (d : ℕ) (h : ∀ x, 2^(l x).length ≤ ((s x).length + 2)^d) :
    BoundaryQ s (fun x => TrianglePair.trail (a x) (l x)) :=
  base.trail items (((Tally.length (Computes.source s)).add (Tally.const s 2)).power d) h

def trailInput (b : Boundary) (l : List (Request × Bool)) (n : ℕ) :=
  pairWords (boundaryCode b) (pairWords (trailCode l) (ones n))

theorem trail_machine : ∃ u : Word → Word, PolyTime u ∧
    ∀ b : Boundary, ∀ l : List (Request × Bool), ∀ n : ℕ, 2^l.length ≤ n →
      u (trailInput b l n) = boundaryCode (TrianglePair.trail b l) := by
  let A := {x : Boundary × List (Request × Bool) × ℕ // 2^x.2.1.length ≤ x.2.2}
  let input := fun x : A => trailInput x.val.1 x.val.2.1 x.val.2.2
  have c := Computes.source input
  have base : BoundaryQ input (fun x => x.val.1) := c.fst
  have items : Computes input (fun x => trailCode x.val.2.1) := c.snd.fst
  have budget : Tally input (fun x => x.val.2.2) := c.snd.snd
  obtain ⟨u,t,g⟩ := base.trail items budget (fun x => x.property)
  exact ⟨u,t,fun b l n h => g ⟨(b,l,n),h⟩⟩

#print axioms BoundaryQ.trail
#print axioms BoundaryQ.short
#print axioms trail_machine
end PairedInteger
