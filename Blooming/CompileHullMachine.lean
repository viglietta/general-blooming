import CompileSearchMachine

namespace FiniteDrawing.Compile.Serial
open Complexity Occurrence
open Bridge.Emit (ones)
open Computes (extend num)

def axisAt {A : Type} (p : Tri A) : Axis → A
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2

theorem axisAt_triple {A : Type} (f : Axis → A) (k : Axis) :
    axisAt (triple f) k = f k := by cases k <;> rfl

variable {X : Type} {V : X → Type} {d : X → ℕ}

def ReadsCorners (s : X → Word) (e : ∀ x, V x ≃ Fin (d x)) {m : X → ℕ}
    (a : ∀ x, Fin (m x) → Corn (V x)) :=
  ∀ k : Axis, Computes (extend s (num (n:=m))) (fun y => term (e y.1) (axisAt (a y.1 y.2) k))

def ReadsMark (s : X → Word) (e : ∀ x, V x ≃ Fin (d x)) {n : ℕ}
    (p : ∀ x, Mark (V x) n) :=
  ∀ k : Axis, Computes s (fun x => affine (e x) (axisAt (p x) k))

variable {s : X → Word} {m : X → ℕ} {n : ℕ} {a y : ∀ x, Fin (m x) → Corn (V x)}
  {p q : ∀ x, Mark (V x) n}

theorem ReadsMark.weaken {e : ∀ x, V x ≃ Fin (d x)} (hp : ReadsMark s e p)
    {A : X → Type} (c : ∀ x, A x → Word) :
    ReadsMark (extend s c) (fun z => e z.1) (fun z => p z.1) :=
  fun k => (hp k).weaken c

variable (e : ∀ x, V x ≃ Fin (d x))

theorem slots_mark (i j k : Fin n) : ReadsMark s e (fun _ => (.slot i,.slot j,.slot k)) := by
  have h (t : Fin n) : Computes s (fun x => affine (e x) (Line.slot t)) :=
    (Computes.const s (slotWord t)).change fun x => slotWord_ok (e x) t
  intro u
  cases u
  · exact h i
  · exact h j
  · exact h k

private theorem readsPair {A : X → Type} (c : ∀ x, A x → Word) (a b : ∀ x, Tri (A x))
    (u : ∀ x, A x) (ha : ∀ k, Computes s (fun x => c x (axisAt (a x) k)))
    (hb : ∀ k, Computes s (fun x => c x (axisAt (b x) k))) (hu : Computes s (fun x => c x (u x)))
    (i : Fin 7) : Computes s (fun x => c x (pairRow (a x) (b x) (u x) i)) := by
  fin_cases i
  · exact ha .x
  · exact ha .y
  · exact ha .z
  · exact hb .x
  · exact hb .y
  · exact hb .z
  · exact hu

theorem Computes.literal (s : X → Word) (z : ℤ) :
    Computes s (fun x => term (e x) (.lit z)) :=
  (Computes.const s (one 0 (integerBits (token z)))).change fun x => lit (e x) z

theorem graph_machine (sz : Computes s (fun x => ones (m x)))
    (ha : ReadsCorners s e a) (hy : ReadsCorners s e y) (hp : ReadsMark s e p) (hq : ReadsMark s e q) :
    Computes s (fun x => stream (affine (e x)) (graphTest (a x) (y x) (p x) (q x))) := by
  refine Computes.sNeg (search_machine e 7
    (fun x i => pairRow (a x i) (y x i) (.lit 1))
    (fun x => pairRow (p x) (q x) (.const (.lit 1))) sz ?_ ?_)
  · exact readsPair (s:=extend s (num (n:=m))) (fun z => term (e z.1))
      (fun z => a z.1 z.2) (fun z => y z.1 z.2)
      (fun _ => .lit 1) ha hy ((Computes.literal e s 1).weaken _)
  · exact readsPair (fun x => affine (e x)) p q (fun _ => .const (.lit 1))
      hp hq (Computes.lineConst e n (Computes.literal e s 1))

theorem inside_machine (sz : Computes s (fun x => ones (m x)))
    (ha : ReadsCorners s e a) (hp : ReadsMark s e p) :
    Computes s (fun x => stream (affine (e x)) (insideTest (a x) (p x))) := by
  refine graph_machine e sz ha (y:=fun _ _ => (.lit 0,.lit 0,.lit 0)) ?_ hp
    (q:=fun _ => (.const (.lit 0),.const (.lit 0),.const (.lit 0))) ?_
  · intro k
    cases k <;> exact (Computes.literal e s 0).weaken _
  · intro k
    cases k <;> exact Computes.lineConst e n (Computes.literal e s 0)

theorem agree_machine (hp : ReadsMark s e p) (hq : ReadsMark s e q) :
    Computes s (fun x => stream (affine (e x)) (agree (p x) (q x))) := by
  have h (k : Axis) : Computes s (fun x => affine (e x)
      ((axisAt (p x) k).sub (axisAt (q x) k))) :=
    ((hp k).combine (hq k) (subWord n) (subWord_poly n)).change fun x => subWord_ok (e x) _ _
  unfold agree eq
  exact Computes.sBoth (Computes.sAtom true (h .x))
    (Computes.sBoth (Computes.sAtom true (h .y)) (Computes.sAtom true (h .z)))

#print axioms graph_machine
#print axioms inside_machine
#print axioms agree_machine
end FiniteDrawing.Compile.Serial
