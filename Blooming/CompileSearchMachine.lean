import CompileAffineTape
import CompileStreamLoop

namespace FiniteDrawing.Compile.Serial
open Complexity
open Bridge.Emit (ones)
open Computes (extend num)

namespace Computes
variable {X : Type} {s f g h i : X → Word}

theorem four (a : Computes s f) (b : Computes s g) (c : Computes s h) (d : Computes s i)
    (u : Word → Word → Word → Word → Word)
    (p : ∀ {k l m n : Word → Word}, PolyTime k → PolyTime l → PolyTime m → PolyTime n →
      PolyTime (fun w => u (k w) (l w) (m w) (n w))) :
    Computes s (fun x => u (f x) (g x) (h x) (i x)) := by
  obtain ⟨_,a,ha⟩ := a
  obtain ⟨_,b,hb⟩ := b
  obtain ⟨_,c,hc⟩ := c
  obtain ⟨_,d,hd⟩ := d
  exact ⟨_,p a b c d,fun x => by rw [ha,hb,hc,hd]⟩

theorem skipPivot {m : X → ℕ} {u : (Σ x, Fin (m x)) → Word}
    (a : Computes (extend s (num (n:=m))) u) :
    Computes (extend (extend s (num (n:=m))) (num (n:=fun y => m y.1)))
      (fun y => u ⟨y.1.1,y.2⟩) := by
  let c := num (n:=m)
  let d := num (n:=fun y : Σ x, Fin (m x) => m y.1)
  exact a.lift (fun y : Σ z : Σ x, Fin (m x), Fin (m z.1) => ⟨y.1.1,y.2⟩)
    (((outer s c).weaken d).pair (inner (extend s c) d))

variable {V : X → Type} {d : X → ℕ} (e : ∀ x, V x ≃ Fin (d x))

theorem lineConst (n : ℕ) {p : ∀ x, Poly (V x)}
    (a : Computes s (fun x => term (e x) (p x))) :
    Computes s (fun x => affine (e x) (Line.const (p x) : Line (V x) n)) :=
  (a.map (constWord_poly n)).change fun x => constWord_ok (e x) _ _

theorem termOpp {p : ∀ x, Poly (V x)} (a : Computes s (fun x => term (e x) (p x))) :
    Computes s (fun x => term (e x) (p x).opp) := by
  apply ((const s (one 0 (integerBits (token (-1))))).combine a (two 3) (two_poly 3)).change
  intro x
  rw [lit (e x),prod]
  rfl

theorem lineOpp {n : ℕ} {p : ∀ x, Line (V x) n}
    (a : Computes s (fun x => affine (e x) (p x))) :
    Computes s (fun x => affine (e x) (p x).opp) :=
  (a.map (oppWord_poly n)).change fun x => oppWord_ok (e x) _

end Computes

theorem search_machine {X : Type} {s : X → Word} {m : X → ℕ} {V : X → Type} {d : X → ℕ}
    (e : ∀ x, V x ≃ Fin (d x)) (k : ℕ) {n : ℕ}
    (A : ∀ x, Fin (m x) → Fin k → Poly (V x)) (C : ∀ x, Fin k → Line (V x) n)
    (sz : Computes s (fun x => ones (m x)))
    (ha : ∀ j, Computes (extend s (num (n:=m))) (fun y => term (e y.1) (A y.1 y.2 j)))
    (hc : ∀ j, Computes s (fun x => affine (e x) (C x j))) :
    Computes s (fun x => stream (affine (e x)) (search k (A x) (C x))) := by
  induction k generalizing X with
  | zero => exact Computes.const s streamBot
  | succ k ih =>
    let Y := Σ x, Fin (m x)
    let ep (y : Y) := e y.1
    let c := num (n:=m)
    let r := num (n:=fun y : Y => m y.1)
    have skip := ih e (fun x i j => A x i j.succ) (fun x j => C x j.succ) sz
      (fun j => ha j.succ) (fun j => hc j.succ)
    have pivot := ih (s:=extend s c) (m:=fun y : Y => m y.1)
      (V:=fun y => V y.1) (d:=fun y => d y.1) ep
      (fun y i j => rowNext (A y.1 y.2 0) (A y.1 y.2 j.succ)
        (A y.1 i 0) (A y.1 i j.succ))
      (fun y j => goalNext (A y.1 y.2 0) (A y.1 y.2 j.succ)
        (C y.1 0) (C y.1 j.succ))
      (sz.weaken c)
      (fun j => (((ha 0).weaken r).four ((ha j.succ).weaken r)
        (ha 0).skipPivot (ha j.succ).skipPivot rowNextWord rowNextWord_poly).change
          fun z => rowNextWord_ok (e z.1.1) _ _ _ _)
      (fun j => ((ha 0).four (ha j.succ) ((hc 0).weaken c) ((hc j.succ).weaken c)
        (goalNextWord n) (goalNextWord_poly n)).change
          fun y => goalNextWord_ok (e y.1) _ _ _ _)
    simp only [search,ge,lt,ne]
    refine Computes.sEither (Computes.sBoth (Computes.allFin _ sz ?_) ?_)
      (Computes.sEither (Computes.sBoth (Computes.allFin _ sz ?_) ?_)
        (Computes.sEither skip (Computes.anyFin _ sz (Computes.sBoth ?_ pivot))))
    · exact Computes.sNeg (Computes.sAtom false (Computes.lineConst ep n (ha 0)))
    · exact Computes.sAtom false (hc 0)
    · exact Computes.sNeg (Computes.sAtom false (Computes.lineConst ep n (Computes.termOpp ep (ha 0))))
    · exact Computes.sAtom false (Computes.lineOpp e (hc 0))
    · exact Computes.sNeg (Computes.sAtom true (Computes.lineConst ep n (ha 0)))

#print axioms search_machine

end FiniteDrawing.Compile.Serial
