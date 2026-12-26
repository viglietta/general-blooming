import StripPositiveCycle

noncomputable section
namespace PairedInteger.Strip.Topology
open SaddlePolygon (Point)
open SaddlePolygon.Boundary (turn cycle flip)
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {d : ℕ} {P : Fin d → Point}

def strictSide (P : Fin d → Point) (i : Fin d) :=
  ∃ a b c : ℝ,
    let f := fun X : Point => a*X.1 + b*X.2 + c
    f (P i) = 0 ∧ f (P (step i)) = 0 ∧ ∀ w, i ≠ w → step i ≠ w → f (P w) < 0

theorem distinct_next (n : 3 ≤ d) (h : ∀ i, strictSide P i) (i : Fin d) : P i ≠ P (step i) := by
  obtain ⟨a,b,c,z,w,u⟩ := h (back i)
  have g := u (step i) (turn_ne n i) (by rw [step_back]; exact (step_ne n i).symm)
  intro e
  rw [step_back,e] at w
  exact g.ne w

theorem orient_edge (n : 3 ≤ d) (h : ∀ i, strictSide P i) (i : Fin d) :
    (∀ j, i ≠ j → step i ≠ j → 0 < turn (P i) (P (step i)) (P j)) ∨
    (∀ j, i ≠ j → step i ≠ j → turn (P i) (P (step i)) (P j) < 0) := by
  have e := distinct_next n h i
  obtain ⟨a,b,c,u,v,h⟩ := h i
  let p := P i
  let q := P (step i)
  have edge {j : Fin d} (x : i ≠ j) (y : step i ≠ j) :
      b*turn p q (P j) = (q.1-p.1)*(a*(P j).1+b*(P j).2+c) ∧
      -a*turn p q (P j) = (q.2-p.2)*(a*(P j).1+b*(P j).2+c) := by
    change a*p.1+b*p.2+c=0 at u
    change a*q.1+b*q.2+c=0 at v
    unfold turn
    constructor
    · linear_combination ((P j).1-q.1)*u + (p.1-(P j).1)*v
    linear_combination ((P j).2-q.2)*u + (p.2-(P j).2)*v
  have sign (u v : ℝ) (w : v ≠ 0)
      (t : ∀ j, i ≠ j → step i ≠ j → u*turn p q (P j) = v*(a*(P j).1+b*(P j).2+c)) :
      (∀ j, i ≠ j → step i ≠ j → 0 < turn p q (P j)) ∨
      (∀ j, i ≠ j → step i ≠ j → turn p q (P j) < 0) := by
    have f (j) (x : i ≠ j) (y : step i ≠ j) : (v*u)*turn p q (P j) < 0 := by
      rw [mul_assoc,t _ x y,←mul_assoc,←sq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero w) (h j x y)
    rcases le_total (v*u) 0 with a|a
    · exact .inl (fun j x y => lt_of_not_ge (fun t =>
        (f j x y).not_ge (mul_nonneg_of_nonpos_of_nonpos a t)))
    exact .inr (fun j x y => lt_of_not_ge (fun t => (f j x y).not_ge (mul_nonneg a t)))
  by_cases z : q.1 = p.1
  · have t : q.2 ≠ p.2 := fun y => e (Prod.ext z.symm y.symm)
    exact sign (-a) _ (sub_ne_zero.mpr t) (fun _ x y => (edge x y).2)
  exact sign b _ (sub_ne_zero.mpr z) (fun _ x y => (edge x y).1)

def sideAt (P : Fin d → Point) (r : Bool) (i : Fin d) :=
  ∀ j, i ≠ j → step i ≠ j → 0 < turn (P (first r i)) (P (last r i)) (P j)

theorem adjacent_sign (n : 3 ≤ d) (h : ∀ i, strictSide P i) {r : Bool} {i : Fin d}
    (e : sideAt P r i) : sideAt P r (step i) := by
  have w : i ≠ step (step i) := fun q => turn_ne n i ((congrArg back q).trans (back_step _))
  have c := e (step (step i)) w (step_ne n _).symm
  cases r
  · change 0 < turn (P i) (P (step i)) (P (step (step i))) at c
    rw [cycle] at c
    exact (orient_edge n h (step i)).resolve_right
      (fun t => (t i (step_ne n i) w.symm).not_ge c.le)
  change 0 < turn (P (step i)) (P i) (P (step (step i))) at c
  rw [SaddlePolygon.Boundary.flip] at c
  have u := (orient_edge n h (step i)).resolve_left
    (fun t => (not_le.mpr (t i (step_ne n i) w.symm)) (neg_pos.mp c).le)
  intro j a b
  change 0 < turn (P (step (step i))) (P (step i)) (P j)
  rw [cycle,SaddlePolygon.Boundary.flip]
  exact neg_pos.mpr (u j a b)

theorem oriented (n : 3 ≤ d) (h : ∀ i, strictSide P i) :
    ∃ C : Cycle d, C.p = P := by
  let k : Fin d := ⟨0,by omega⟩
  have u : ∃ r, sideAt P r k := by
    rcases orient_edge n h k with e|e
    · exact ⟨false,e⟩
    refine ⟨true,fun j a b => ?_⟩
    change 0 < turn (P (step k)) (P k) (P j)
    rw [cycle,SaddlePolygon.Boundary.flip]
    exact neg_pos.mpr (e j a b)
  obtain ⟨r,w⟩ := u
  refine ⟨⟨n,P,r,?_⟩,rfl⟩
  intro i
  change sideAt P r i
  rcases i with ⟨i,t⟩
  induction i with
  | zero => exact w
  | succ i ih =>
    have v : step (⟨i,by omega⟩ : Fin d) = ⟨i+1,t⟩ := by
      apply Fin.ext
      simp only [step_eq,ite_eq_left t]
    rw [←v]
    exact adjacent_sign n h (ih (by omega))

#print axioms oriented
end PairedInteger.Strip.Topology
end
