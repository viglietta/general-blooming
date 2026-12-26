import SolverBookOutputMarks

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open SaddleKin (V Side point)
open Attach (PageData)
open FanSample.Deck (Pt)
open Balance.Zigzag
open Clear.Order.Layout (Tile upper rep limits bound face spine decode)
open scoped Classical
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {u : Ω → ℕ → Pt}

open Serial (labels)

theorem decidePoint {P : Ω → Prop} [DecidablePred P] {f g : Ω → V}
    (b : Computes s (fun x => [decide (P x)])) (u : VectorData s f) (v : VectorData s g) :
    VectorData s (fun x => if P x then f x else g x) := by
  constructor
  · exact (Scalar.branch b u.fst v.fst).change fun x => by split <;> rfl
  · exact (Scalar.branch b u.snd v.snd).change fun x => by split <;> rfl
  exact (Scalar.branch b u.thd v.thd).change fun x => by split <;> rfl

theorem vector_eq {f g : Ω → V} (b : VectorData s f) (h : ∀ x, f x = g x) : VectorData s g :=
  (funext h) ▸ b

def pairAt {m : ℕ} (h : 0 < m) (j : ℕ) : Fin m :=
  ⟨if j/2 < m then j/2 else 0,by split <;> omega⟩

structure Interleaved (s : Ω → Word) (n : Ω → ℕ) (u : Ω → ℕ → Pt) : Prop where
  size : Count s n
  nonzero : ∀ x, 0 < n x
  even : VectorData (family s (fun x => Fin (n x))) (fun y => point (u y.1 (2*y.2.val)))
  odd : VectorData (family s (fun x => Fin (n x))) (fun y => point (u y.1 (2*y.2.val+1)))
  tail : ∀ i : Fin 4, VectorData s (fun x => point (u x (2*n x+i.val)))

namespace Interleaved
variable (h : Interleaved s n u)
include h

theorem query {Y : Type} {v : Y → Word} (p : Y → Ω) (b : Computes v (fun y => s (p y)))
    {j : Y → ℕ} (w : Count v j) (r : ∀ y, j y < 2*n (p y)+4) :
    VectorData v (fun y => point (u (p y) (j y))) := by
  have e := h.size.lift p b
  have a := Count.mul (Count.const v 2) e
  have c : Count v (fun y => (pairAt (h.nonzero (p y)) (j y)).val) :=
    Count.branch (Count.lt (Count.half w) e) (Count.half w) (Count.const v 0)
  let m := fun y => (⟨p y,pairAt (h.nonzero (p y)) (j y)⟩ : Sigma (fun x => Fin (n x)))
  have t := decidePoint (Count.eq (Count.parity w) (Count.const v 0))
    (vector_lift h.even m (b.pair c)) (vector_lift h.odd m (b.pair c))
  have k := Count.sub w a
  have z := decidePoint (Count.eq k (Count.const v 0)) (vector_lift (h.tail 0) p b)
    (decidePoint (Count.eq k (Count.const v 1)) (vector_lift (h.tail 1) p b)
      (decidePoint (Count.eq k (Count.const v 2)) (vector_lift (h.tail 2) p b)
        (vector_lift (h.tail 3) p b)))
  refine vector_eq (decidePoint (Count.lt w a) t z) ?_
  intro y
  have := r y
  simp only [m,pairAt]
  split_ifs <;> apply congrArg point <;> apply congrArg (u (p y)) <;> norm_num <;> omega

theorem marks : Marks s n u := by
  let d := labels (fun x => Fin (2*n x+4))
  refine ⟨h.size,?_⟩
  exact h.query (Y:=Sigma (fun x => Fin (2*n x+4))) Sigma.fst (Computes.outer s d)
    (j:=fun y => y.2.val) (Computes.inner s d) (fun y => y.2.isLt)

#print axioms marks
end Interleaved
end TriangleTree.Book.Output
