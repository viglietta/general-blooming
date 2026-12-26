import SolverSampleAssemble

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

def cyclic {n : ℕ} (d : Side) (f : Fin n → V) :=
  ∀ i j k, i < j → j < k → 0 < area d (f i) (f j) (f k)

def extend {n : ℕ} (p : V) (f : Fin n → V) : Fin (n+1) → V :=
  Fin.cases p f

theorem prepend {n : ℕ} {d : Side} {f : Fin n → V} (p : V) (a : cyclic d f)
    (b : ∀ j k, j < k → 0 < area d p (f j) (f k)) :
    cyclic d (extend p f) := by
  intro i j k u v
  induction k using Fin.cases with
  | zero => exact (Nat.not_lt_zero j.val v).elim
  | succ k =>
    induction j using Fin.cases with
    | zero => exact (Nat.not_lt_zero i.val u).elim
    | succ j =>
      have h : j < k := Nat.lt_of_succ_lt_succ v
      induction i using Fin.cases with
      | zero => simpa [extend] using b j k h
      | succ i => simpa [extend] using a i j k (Nat.lt_of_succ_lt_succ u) h

variable {m : ℕ}

def Chart.corners (C : Chart m) : Fin (m+3) → V :=
  extend C.apex (extend C.pivot C.sample)

theorem Chart.convex (C : Chart m) (s : cyclic C.side C.sample)
    (p : ∀ i j, i < j → 0 < area C.side C.pivot (C.sample i) (C.sample j)) :
    cyclic C.side C.corners := by
  apply prepend _ (prepend _ s p)
  intro i j h
  induction j using Fin.cases with
  | zero => exact (Nat.not_lt_zero i.val h).elim
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa [extend] using C.root j
    | succ i => simpa [extend] using C.turn i j (Nat.lt_of_succ_lt_succ h)

theorem secant_pos {d : Side} {P Q R : V} (s : d.Y P < d.Y Q) (u : d.Y Q < d.Y R)
    (a : secant d P Q < secant d Q R) : 0 < area d P Q R := by
  have g := (div_lt_div_iff₀ (sub_pos.mpr s) (sub_pos.mpr u)).mp a
  unfold area
  linarith only [g]

theorem Strip.convex (L : Strip m) (d : Side) {r : ℝ} (i : ℕ) (a : ℝ)
    (s : SaddleMount.Pair.Small r) (ok : ∀ j, Fits (L.profile j)) :
    cyclic d (L.node d r i a) :=
  fun _ _ _ x y => secant_pos (L.along_strict d i a s ok x) (L.along_strict d i a s ok y)
    (L.strict_bend d i a s ok x y)

#print axioms Strip.convex
#print axioms Chart.convex

end TriangleTree.FanSample
