import SolverAddressMeet
import SolverRunSearch

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open SourceSpace (Bits)
open Emit (ones)
open SectionTerms (onVector)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {r : X → Query} {d : ∀ x, SweepData (r x)}

theorem usable_space (a : Input s r d) {v : X → ℕ} (h : Short s v) :
    Space s (fun x => [decide (usable (d x) (v x))]) := by
  apply ((h.le_bit (Short.const s 1)).orDecide (active_space a h)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,usable]

theorem adjacent_space (a : Ready s r d) (test : CutTest s r)
    {i j : ∀ x, Bits (d x).w} (hi : Space s (fun x => (i x).val))
    (hj : Space s (fun x => (j x).val)) :
    Space s (fun x => [decide ((d x).adjacent (i x) (j x))]) := by
  have u := Short.ofWord hi
  have v := Short.ofWord hj
  have link := meet_space (A:=fun x => trace (d x) (Controller.value (i x).val))
    (B:=fun x => trace (d x) (Controller.value (j x).val)) test (a.read u) (a.read v)
  apply ((usable_space a.toInput u).andDecide
    ((usable_space a.toInput v).andDecide link)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact (adjacent_iff (d x) (i x) (j x)).symm

theorem path_space (a : Ready s r d) (test : CutTest s r) :
    Space s (fun x => [decide (r x).path]) := by
  apply a.toInput.toReadable.on_requests
  intro Y t x i j ctx hi hj
  exact adjacent_space (i:=i) (j:=j) (a.lift x ctx) (CutTest.lift test x ctx) hi hj

theorem of_cuts {L : X → ℕ} {p : X → Poly}
    (hn : Space s (fun x => ones (r x).n))
    (hp : Space s (fun x => (r x).P.toData.toBits))
    (hh : Space s (fun x => (r x).h.toData.toBits))
    (start : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).src))
    (stop : VectorRead s (n:=fun x => (r x).n) (fun x => (r x).dst))
    (hL : Short s L) (hr : PolyAccess s p)
    (ne : ∀ x, p x ≠ 0) (le : ∀ x, natDegree (p x) ≤ L x)
    (src : ∀ x, (p x).eval (onVector (r x).n (r x).h (r x).src) = 0)
    (dst : ∀ x, (p x).eval (onVector (r x).n (r x).h (r x).dst) = 0)
    (test : CutTest s r) :
    Space s (fun x => [decide (r x).path]) := by
  obtain ⟨d,data⟩ := prepare (r:=r) hn hp hh hL hr ne le src dst
  exact path_space (d:=d) ⟨⟨data,hn,hp,hh⟩,start,stop⟩ test

#print axioms path_space
#print axioms of_cuts
end
end Bridge.Workspace.Param.Address
