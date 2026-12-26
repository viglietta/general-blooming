import SolverSampleClipFrame

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck

namespace Order
variable {m : ℕ} (d : Side) (u : Fin m → Pt)
    {a b i : Fin m} {L R : Set Pt}

def turn (a b : Fin m) (z : Pt) :=
  det d (SaddleKin.point (u a)) (SaddleKin.point (u b)) (SaddleKin.point z)

def strict := ∀ a b i, a < b → b < i → turn d u a b (u i) < 0

def Arc (L R : Set Pt) : Prop := ∃ a b, a < b ∧ u a ∈ R ∧ u b ∈ R ∧
  (∀ z ∈ L, ∃ i, z = u i ∧ (i ≤ a ∨ b ≤ i)) ∧ (∀ z ∈ R, ∃ i, z = u i ∧ a ≤ i ∧ i ≤ b)

theorem linear : LinearTest (turn d u a b) := by
  intro x y e p q
  let A := SaddleKin.point (u a)
  let B := SaddleKin.point (u b)
  have h := congrArg (· * (A.x*B.y-A.y*B.x)) e
  change det d A B (SaddleKin.point (x • p + y • q)) =
    x * det d A B (SaddleKin.point p) + y * det d A B (SaddleKin.point q)
  cases d <;> simp only [det,Side.base,projected,SaddleKin.cross,SaddleKin.sub,SaddleKin.point,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      linarith only [h]

theorem zeroA : turn d u a b (u a) = 0 := by
  cases d <;> simp [turn,det,Side.base,projected,SaddleKin.cross,SaddleKin.sub]

theorem zeroB : turn d u a b (u b) = 0 := by
  cases d <;> simp [turn,det,Side.base,projected,SaddleKin.cross,SaddleKin.sub] <;> ring

variable (h : strict d u)
include h

theorem outward (ab : a < b) (l : i < a ∨ b < i) : turn d u a b (u i) < 0 := by
  rcases l with l|l
  · rw [turn,cycle]
    exact h _ _ _ l ab
  exact h _ _ _ ab l

theorem inward (l : a < i) (k : i < b) : 0 < turn d u a b (u i) := by
  rw [turn,exchange,neg_pos]
  exact h _ _ _ l k

theorem divide (e : Arc u L R) : Divide L R := by
  obtain ⟨a,b,lt,f,g,v,w⟩ := e
  refine ⟨_,negative (linear d u (a:=a) (b:=b)),?_,?_⟩
  · intro z hz
    obtain ⟨j,rfl,t⟩ := v z hz
    rcases t with t|t
    · rcases t.eq_or_lt with p|p
      · subst j
        exact ⟨neg_nonneg.mpr (zeroA d u).le,fun _ => f⟩
      have p' := neg_pos.mpr (outward d u h lt (.inl p))
      exact ⟨p'.le,fun y => (p'.ne' y).elim⟩
    rcases t.eq_or_lt with p|p
    · subst j
      exact ⟨neg_nonneg.mpr (zeroB d u).le,fun _ => g⟩
    have p' := neg_pos.mpr (outward d u h lt (.inr p))
    exact ⟨p'.le,fun y => (p'.ne' y).elim⟩
  intro z hz
  obtain ⟨j,rfl,s,t⟩ := w z hz
  apply neg_nonpos.mpr
  rcases s.eq_or_lt with e|e
  · subst j; exact (zeroA d u).ge
  rcases t.eq_or_lt with k|k
  · subst j; exact (zeroB d u).ge
  exact (inward d u h e k).le

#print axioms divide
end Order
end TriangleTree.Book.Clear
