import SolverShellShiftCount

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity DividerSpine SaddleMount
set_option maxHeartbeats 300000
variable {X : Type} {s : X → Word} {n : X → ℕ} {r a D : X → ℝ}

namespace Scalar

theorem spacing (h : Count s n) : Scalar s (fun x => pitch (n x)) :=
  (one s).div ((numeral s 1000).mul ((numeral s 16).power h))

theorem station (h : Count s n) : Scalar s (fun x => center (n x)) :=
  (one s).add (((numeral s 16).div (numeral s 15)).mul
    ((spacing (Count.const s 0)).sub (spacing h)))

theorem midpoint (h : Count s n) : Scalar s (fun x => mid (n x)) :=
  (station h).add ((spacing h).div (numeral s 2))

theorem aim (hr : Scalar s r) (ha : Scalar s a) (h : Count s n) :
    Scalar s (fun x => interceptAt (r x) (a x) (n x)) := by
  have m := (natural h).add (one s)
  have z := ((numeral s 2).mul (hr.pow 20)).mul m
  have w := ha.mul ((one s).div (hr.pow 3))
  exact (m.add (z.mul w)).div ((one s).sub (z.mul (hr.pow 10)))

theorem increment (hr : Scalar s r) (ha : Scalar s a) (h : Count s n) :
    Scalar s (fun x => step (interceptAt (r x) (a x)) (n x)) :=
  ((aim hr ha (Count.add h (Count.const s 1))).sub (aim hr ha h)).div (midpoint h)

private theorem cumulative_eq (I : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map (step I)).sum = slope I k := by
  induction k with
  | zero => simp [slope]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,slope]
    simp

theorem cumulative (hr : Scalar s r) (ha : Scalar s a) (h : Count s n) :
    Scalar s (fun x => slope (interceptAt (r x) (a x)) (n x)) :=
  (range_sum h (fun x => step (interceptAt (r x) (a x)))
    (increment hr.outer ha.outer (Count.index s))).change fun _ => cumulative_eq _ _

theorem level (hr : Scalar s r) (hd : Scalar s D) (h : Count s n) :
    Scalar s (fun x => levels (r x) (D x) (n x)) :=
  (hr.pow 45).mul (((numeral s 1000).mul hd).power h)

end Scalar

structure RailData (s : X → Word) {r : X → ℝ} (R : ∀ x, Rail (r x)) : Prop where
  radius : Scalar s r
  sign : Scalar s (fun x => (R x).s)
  idx : Scalar s (fun x => (R x).i)
  offset : Scalar s (fun x => (R x).I)
  slope : Scalar s (fun x => (R x).A)
  center : Scalar s (fun x => (R x).u)

theorem RailData.station {N : X → ℕ} (S : ∀ x, Space (r x) (N x))
    (sign : ∀ x, a x * a x = 1) (lo : ∀ x, 1 ≤ n x) (hi : ∀ x, n x ≤ N x)
    (hr : Scalar s r) (ha : Scalar s a) (h : Count s n) :
    RailData s (r:=r) (fun x => (S x).rail (sign x) (n x) (lo x) (hi x)) := by
  have k := Count.sub h (Count.const s 1)
  exact ⟨hr,ha,Scalar.natural h,Scalar.aim hr ha k,
    (Scalar.cumulative hr ha k).div ((Scalar.one s).div (hr.pow 40)),Scalar.station k⟩

#print axioms Scalar.cumulative
#print axioms Scalar.level
#print axioms RailData.station
end FreeNet.Distributed.Twelve.ShellScale.Code
