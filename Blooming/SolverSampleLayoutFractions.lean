import SolverSampleLayoutLine

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open FanSample.Clip (Interval)
variable {Y : Type} (e : Y ≃ Fin n) (l : Y → Interval) (s : Interval) (f : ℝ)

def fractions (i : ℕ) :=
  if h : i/2 < n then
    let a := l (e.symm ⟨i/2,h⟩)
    if i%2 = 0 then a.l else a.u
  else if i = 2*n then s.l else if i = 2*n+1 then s.u else f

theorem even (i : Fin n) : fractions e l s f (2*i.val) = (l (e.symm i)).l := by
  simp [fractions,i.isLt]

theorem odd (i : Fin n) : fractions e l s f (2*i.val+1) = (l (e.symm i)).u := by
  have h : (2*i.val+1)/2 = i.val := by omega
  simp [fractions,h,i.isLt]

theorem far_first : fractions e l s f (2*n) = s.l := by simp [fractions]
theorem far_last : fractions e l s f (2*n+1) = s.u := by
  rw [fractions,dite_eq_right (by omega : ¬ (2*n+1)/2 < n),ite_eq_right (by omega),ite_eq_left rfl]
theorem connector : fractions e l s f (2*n+2) = f := by
  rw [fractions,dite_eq_right (by omega : ¬ (2*n+2)/2 < n),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem cases_index {i : ℕ} (h : i ≤ 2*n+2) :
    (∃ j : Fin n, i = 2*j.val ∨ i = 2*j.val+1) ∨ i = 2*n ∨ i = 2*n+1 ∨ i = 2*n+2 := by
  rcases lt_or_ge i (2*n) with p|p
  · exact .inl ⟨⟨i/2,by omega⟩,show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega⟩
  omega

theorem pack (h : 0 < n)
    (a : ∀ i, (l i).l = 0 ↔ (e i).val = 0) (b : ∀ i, (l i).u < 1)
    (c : 0 < s.l) (p : s.u < 1) (q : 0 < f) (r : f < 1) :
    Fractions n (fractions e l s f) := by
  have g (j : Fin n) : (l (e.symm j)).l = 0 ↔ j.val = 0 := by
    rw [a,e.apply_symm_apply]
  have u (i : ℕ) (z : i ≤ 2*n+2) :
      0 ≤ fractions e l s f i ∧ fractions e l s f i < 1 ∧
      (0 < i → 0 < fractions e l s f i) := by
    rcases cases_index z with ⟨j,rfl|rfl⟩|rfl|rfl|rfl
    · rw [even]
      let y := l (e.symm j)
      refine ⟨y.low,y.lt.trans (b _),fun k => y.low.lt_of_ne ?_⟩
      exact fun t => (show j.val ≠ 0 by omega) ((g j).mp t.symm)
    · rw [odd]
      let y := l (e.symm j)
      exact ⟨y.low.trans y.lt.le,b _,fun _ => y.low.trans_lt y.lt⟩
    · rw [far_first]
      exact ⟨c.le,s.lt.trans p,fun _ => c⟩
    · rw [far_last]
      exact ⟨(c.trans s.lt).le,p,fun _ => c.trans s.lt⟩
    rw [connector]
    exact ⟨q.le,r,fun _ => q⟩
  refine ⟨fun i z => (u i z).1,fun i z => (u i z).2.1,?_,fun i t z => (u i z).2.2 t,?_⟩
  · intro j k
    rcases k.eq_or_lt with rfl|k
    · rw [far_first,far_last]; exact s.lt
    rw [even e l s f ⟨j,k⟩,odd e l s f ⟨j,k⟩]
    exact (l _).lt
  exact (even e l s f ⟨0,h⟩).trans ((g ⟨0,h⟩).mpr rfl)

#print axioms pack
end Layout
end TriangleTree.Book.Clear.Order
