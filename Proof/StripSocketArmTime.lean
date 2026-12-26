import StripSocketActual

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Develop
open SaddleMount.Strip.Source
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 270000

theorem drift_coordinate (f : Plane → ℚ) (f0 : f 0 = 0) (fa : ∀ a b, f (a+b) = f a + f b)
    {m : ℕ} (p : Fin m → Plane) (u : Fin m → ℚ) {i : ℕ} (d : i ≤ m) :
    f (driftSum p u i) =
      (List.ofFn (fun t : Fin i => f ((u (t.castLE d))⁻¹ • p (t.castLE d)))).foldl (·+·) 0 := by
  induction i with
  | zero => simp [driftSum,f0]
  | succ i ih =>
    rw [driftSum,dite_eq_left (show i < m from d),fa,ih (Nat.le_of_succ_le d),List.ofFn_succ',
      List.concat_eq_append,List.foldl_append]
    rfl

variable {X : Type} {s : X → Word} {a n b : X → Plane} {l : X → List Hinge}
  {r : X → ℚ} {m i k : X → ℕ} {p : ∀ x, Fin (m x) → Plane} {u : ∀ x, Fin (m x) → ℚ}

theorem PlaneQ.coeff (f : PlaneQ s a) (g : Q s r) : PlaneQ s (fun x => r x • a x) :=
  PlaneQ.mk (f.normal.smul g) (g.mul f.height)

theorem PlaneQ.plus (f : PlaneQ s a) (g : PlaneQ s n) : PlaneQ s (fun x => a x + n x) :=
  PlaneQ.mk (f.normal.add g.normal) (f.height.add g.height)

theorem PlaneQ.carry (f : PlaneQ s a) (h : Computes s (fun x => traceCode (l x))) :
    PlaneQ s (fun x => carryPlanes (l x) (a x)) := by
  apply (f.direct h).change
  intro x
  exact congrArg planeCode (direct_eq _ _)

theorem drift_cost (h : Computes s (fun x => pinTable (p x) (u x)))
    (k : Tally s i) (d : ∀ x, i x ≤ m x) : PlaneQ s (fun x => driftSum (p x) (u x) (i x)) := by
  let idx := Computes.num (n:=i)
  let ctx := Computes.extend s idx
  let j := fun y : Σ x, Fin (i x) => y.2.castLE (d y.1)
  have q : Tally ctx (fun y => (j y).val) := Computes.inner s idx
  obtain ⟨v,w⟩ := pin_time (s:=ctx) (m:=fun y => m y.1)
    (p:=fun y => p y.1) (u:=fun y => u y.1) (h.weaken idx) j q
  have inv : Q ctx (fun y => (u y.1 (j y))⁻¹) := by
    apply ((Q.const ctx 1).div w).change
    intro y
    exact congrArg qcode (one_div _)
  have z := v.coeff inv
  have coord (f : Plane → ℚ) (f0 : f 0 = 0) (fa : ∀ a b, f (a+b) = f a + f b)
      (g : Q ctx (fun y => f ((u y.1 (j y))⁻¹ • p y.1 (j y)))) :
      Q s (fun x => f (driftSum (p x) (u x) (i x))) := by
    have t := packedRange (code:=qcode) k (fun x b =>
      f ((u x (b.castLE (d x)))⁻¹ • p x (b.castLE (d x)))) g
    simp only [PathList.range_eq] at t
    apply (Q.sum_list t).change
    intro x
    exact congrArg qcode (drift_coordinate f f0 fa (p x) (u x) (d x)).symm
  exact PlaneQ.mk (VecQ.mk (coord (fun b => b.1.1) rfl (fun _ _ => rfl) z.normal.x)
    (coord (fun b => b.1.2.1) rfl (fun _ _ => rfl) z.normal.y)
    (coord (fun b => b.1.2.2) rfl (fun _ _ => rfl) z.normal.z))
    (coord Prod.snd rfl (fun _ _ => rfl) z.height)

theorem PlaneQ.factor (nq : PlaneQ s n) (t : Q s r) :
    Q s (fun x => normFactor (r x) (n x)) :=
  (t.pow 2).mul (nq.normal.dot nq.normal)

theorem PlaneQ.lateral (nq : PlaneQ s n) (t : Q s r) :
    Q s (fun x => SaddleMount.Strip.Source.lateral (r x) (n x)) :=
  ((Q.const s 2).mul t).div ((nq.factor t).add (Q.const s 1))

theorem PlaneQ.makeSide (f : PlaneQ s a) (nq : PlaneQ s n) (t : Q s r) :
    PlaneQ s (fun x => SaddleMount.Strip.Source.makeSide (r x) (a x) (n x)) :=
  let g := nq.factor t
  (f.coeff ((g.sub (Q.const s 1)).div (g.add (Q.const s 1)))).plus (nq.coeff (nq.lateral t))

theorem side_cost (f : PlaneQ s a) (nq : PlaneQ s n)
    (h : Computes s (fun x => pinTable (p x) (fun _ => crease (k x))))
    (w : Tally s k) (z : Tally s i) (d : ∀ x, i x ≤ m x) :
    PlaneQ s (fun x => Strip.Socket.sideAt (a x) (p x) (k x) (i x) (n x)) :=
  (f.tangentPlane nq w).plus ((drift_cost (p:=p) (u:=fun x _ => crease (k x)) h z d).coeff
    ((Q.const s 2).div w.stripParameter))

#print axioms side_cost
end PairedInteger
