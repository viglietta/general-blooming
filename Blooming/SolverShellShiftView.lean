import SolverShellShiftChoices
import SolverShellShiftShape

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddlePolygon SaddlePolygon.Boundary
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 300000

structure View where
  K : Set Point
  P : Outline K
  i : P.Vertex

namespace View

def size (W : View) := W.P.n W.i + 1
def select (W : View) (n : ℕ) : W.P.Index W.i :=
  if h : n < W.size then ⟨n,h⟩ else 0
def atNum (W : View) (n : ℕ) := (W.P.labels W.i (W.select n)).val
abbrev Data {Ω : Type} (s : Ω → Word) (W : Ω → View) :=
  ShapeData s (fun x => (W x).P) (fun x => (W x).i)

variable {Ω : Type} {s : Ω → Word} {V : Ω → View}

theorem write (a : Data s V) {j : Ω → ℕ} (t : Count s j) :
    PointData s (fun x => (V x).atNum (j x)) := by
  have b : Count s (fun x => (V x).size) := a.size
  apply a.read (fun x => (V x).select (j x))
  apply (Count.branch (Count.lt t b) t (Count.const _ 0)).change
  intro x
  dsimp only [select]
  split <;> rfl

theorem fromRead (n : Count s (fun x => (V x).size))
    (e : ∀ {Y : Type} {u : Y → Word} (f : Y → Ω), Computes u (fun y => s (f y)) →
      ∀ j : Y → ℕ, Count u j → PointData u (fun y => (V (f y)).atNum (j y))) :
    Data s V := by
  let c := Computes.num (n:=fun x => (V x).size)
  have g := e Sigma.fst (Computes.outer s c) (fun z => z.2.val) (Computes.inner s c)
  have w (z : Σ x, Fin (V x).size) :
      (V z.1).atNum z.2.val = ((V z.1).P.labels (V z.1).i z.2).val := by
    rw [atNum,select,dite_eq_left z.2.isLt]
    exact congrArg (fun i => ((V z.1).P.labels (V z.1).i i).val) (Fin.ext rfl)
  exact ⟨n,g.fst.change (fun y => congrArg Prod.fst (w y)),
    g.snd.change (fun y => congrArg Prod.snd (w y))⟩

theorem byBit {b : Ω → Bool} (d : Computes s (fun x => [b x]))
    (W : Ω → Bool → View) (h : ∀ c : Bool, Data s (fun x => W x c)) :
    Data s (fun x => W x (b x)) := by
  apply fromRead
  · apply (d.choose (h true).size (h false).size).change
    intro x
    dsimp only
    cases b x <;> rfl
  intro Y u f g j t
  have p := write (V:=fun y => W (f y) true) ((h true).lift f g) t
  have q := write (V:=fun y => W (f y) false) ((h false).lift f g) t
  have e := PointData.branch (Flag.bit (d.lift f g)) p q
  constructor
  · exact e.fst.change fun y => by cases b (f y) <;> rfl
  exact e.snd.change fun y => by cases b (f y) <;> rfl

variable {A B : Ω → Type} [∀ x, Serial.Layout (A x)] [∀ x, Serial.Layout (B x)]
    {v : ∀ x, A x ⊕ B x}

theorem bySum (d : Computes s (fun x => Serial.code (v x)))
    (W : ∀ x, A x ⊕ B x → View)
    (l : Data (Computes.extend s (Serial.labels A)) (fun y => W y.1 (.inl y.2)))
    (r : Data (Computes.extend s (Serial.labels B)) (fun y => W y.1 (.inr y.2))) :
    Data s (fun x => W x (v x)) := by
  apply fromRead
  · exact Serial.readSum (A:=A) (B:=B) (v:=v) d
      (fun x i => Bridge.Emit.ones (W x i).size) l.size r.size
  intro Y u f g j t
  apply PointData.sumCases (A:=fun y => A (f y)) (B:=fun y => B (f y))
    (v:=fun y => v (f y)) (d.lift f g) (fun y i => (W (f y) i).atNum (j y))
  · let c := Serial.labels (fun y => A (f y))
    have k := l.lift (fun z : Σ y, A (f y) => ⟨f z.1,z.2⟩)
      ((g.weaken c).pair (Computes.inner u c))
    exact write (V:=fun z : Σ y, A (f y) => W (f z.1) (.inl z.2)) k (t.weaken c)
  let c := Serial.labels (fun y => B (f y))
  have k := r.lift (fun z : Σ y, B (f y) => ⟨f z.1,z.2⟩)
    ((g.weaken c).pair (Computes.inner u c))
  exact write (V:=fun z : Σ y, B (f y) => W (f z.1) (.inr z.2)) k (t.weaken c)

#print axioms byBit
#print axioms bySum
end View
end FreeNet.Distributed.Twelve.ShellScale.Code
