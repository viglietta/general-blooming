import SolverBookBound

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V)
open SaddleMount

structure Backbone (r : ℝ) (a b : V) : Prop extends Pair.Small r where
  ax : |a.x| ≤ reach r/100
  ay : a.y = -reach r*(1001/1000)
  az : |a.z| ≤ reach r
  bx : b.x = -reach r*(1001/1000)
  bySide : |b.y| ≤ reach r/100
  bz : |b.z| ≤ reach r

variable {r s : ℝ} {n : ℕ} {E : Type} [Fintype E]

theorem far_end (G : Incidence E n) (S : Space r n) (p : s*s=1) (h : 0 < n) :
    |(G.track S p).place n| ≤ 6/r := by
  let C := G.track S p
  have a := chord_line G S p h le_rfl
  have q := C.chord_bounds h le_rfl
  have y := small_line G S p (show n-1 < n by omega)
  have l : 0 < C.line 0 := positive_line G S p h
  have u : C.chordSlope 0 n ≤ 2/r := q.2.trans ((sub_le_self _ l.le).trans (abs_le.mp y).2)
  change |C.place n| ≤ 6/r
  rw [← (C.chord h le_rfl).2,C.ends.2.1,abs_le]
  change |C.intercept 0 n| ≤ 2/r at a
  constructor <;> linarith only [q.1,u,abs_le.mp a,show (6:ℝ)/r = 3*(2/r) by ring]

theorem reach_pos (h : 0 < r) : 0 < reach r := by unfold reach; positivity

theorem reach_large (h : Pair.Small r) :
    1 ≤ 1/r ∧ 6/r ≤ reach r/100 ∧ 1/r^3 ≤ reach r/2 := by
  have pr := h.pos
  refine ⟨(le_div_iff₀ pr).mpr (by linarith only [h.tiny]),?_,?_⟩ <;>
    unfold reach <;> field_simp
  · linarith only [h.drop 39 0,pow_pos pr 39]
  linarith only [h.drop 37 0,pow_pos pr 37]

theorem far_bounds (h : Pair.Small r) {t : ℝ} (b : |t| ≤ 6/r) :
    |t| ≤ reach r/100 ∧ |1/r^3+r^10*(t-(-reach r*(1001/1000)))| ≤ reach r ∧
    |1/r^3+r^10*(-reach r*(1001/1000)-t)| ≤ reach r := by
  have p := h.pos
  have u := reach_pos p
  obtain ⟨_,q,w⟩ := reach_large h
  have f := b.trans q
  have a : |t-(-reach r*(1001/1000))| ≤ 2*reach r := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp f,u]
  have v := Pair.abs_prod (abs_of_pos (pow_pos p 10)).le a
  have y := mul_le_mul_of_nonneg_right (h.drop 10 0) u.le
  have z := mul_pos (pow_pos p 10) u
  refine ⟨f,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [w,u,y,z,abs_le.mp v,show 0 < 1/r^3 by positivity]

#print axioms far_end
#print axioms far_bounds
end TriangleTree.Book.Attach
