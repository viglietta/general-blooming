import NumericDefs
import SepDefs

namespace SmallLock
open SaddleShell
abbrev IX := Fin 10 × Fin 18
abbrev ZVec := ℤ × ℤ × ℤ
structure Hint where
  turn : Bool
  x : IX
  y : IX
  v : ZVec
deriving Inhabited

structure Table (n : ℕ) where
  P : Fin 10 → ZVec
  Q : Fin 18 → ZVec
  row : Fin n → List IX

namespace Table
variable {n : ℕ} (T : Table n)

def sub (p q : ZVec) : ZVec := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def dot (p q : ZVec) := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def cross (p q : ZVec) : ZVec :=
  (p.2.1*q.2.2-p.2.2*q.2.1,p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)
def dist (p q : ZVec) := dot (sub p q) (sub p q)

structure Plane where
  v : ZVec
  bias : ℤ

def Plane.atPt (A : Plane) (p : ZVec) := dot A.v p + A.bias

def plane (x y z : ZVec) : Plane :=
  let m := cross (sub y x) (sub z x)
  ⟨m,-dot m x⟩

def tri (x y z : ZVec) :=
  let a := dist y x
  let b := dist z x
  let c := dist y z
  (a + b - c)^2 < 4*a*b

def pos (b : Bool) (x : IX) := if b then T.Q x.2 else T.P x.1

def norm (b : Bool) (h : Hint) :=
  if h.turn then cross h.v (sub (T.pos b h.y) (T.pos b h.x)) else h.v

def half (b : Bool) (h : Hint) : Plane :=
  let m := T.norm b h
  ⟨(2*m.1,2*m.2.1,2*m.2.2),-dot m (T.pos b h.x)-dot m (T.pos b h.y)⟩

def p (x : IX) := T.P x.1
def q (x : IX) := T.Q x.2

def first (i : Fin n) := T.p ((T.row i).getD 0 default)
def second (i : Fin n) := T.p ((T.row i).getD 1 default)
def third (i : Fin n) := T.p ((T.row i).getD 2 default)
def sheet (i : Fin n) := plane (T.first i) (T.second i) (T.third i)

def Local (i : Fin n) (vs : List ZVec) : Prop :=
  3 ≤ (T.row i).length ∧
  0 < dot (T.sheet i).v (T.sheet i).v ∧
  tri (T.first i) (T.second i) (T.third i) ∧
  ∀ x ∈ T.row i, (T.sheet i).atPt (T.p x) = 0 ∧ (T.q x).2.2 = 0 ∧
  (∃ v ∈ vs, ∀ y ∈ T.row i, x.1 = y.1 ∨ 0 < dot v (sub (T.p y) (T.p x))) ∧
  ∀ y ∈ T.row i, dist (T.p x) (T.p y) = dist (T.q x) (T.q y)

def Sep (b : Bool) (i j : Fin n) (h : Hint) : Prop :=
  let F := T.half b h
  (∀ x ∈ T.row i, 0 < F.atPt (T.pos b x) ∨
    (F.atPt (T.pos b x) = 0 ∧ ∃ y ∈ T.row j, (if b then y.2 = x.2 else y.1 = x.1))) ∧
  (∀ x ∈ T.row j, F.atPt (T.pos b x) < 0 ∨
    (F.atPt (T.pos b x) = 0 ∧ ∃ y ∈ T.row i, (if b then y.2 = x.2 else y.1 = x.1))) ∧
  (b = false → ∃ x ∈ T.row i, 0 < F.atPt (T.pos b x))

def PairOK (i j : Fin n) (h k : Hint) : Prop :=
  T.Sep false i j h ∧ T.Sep true i j k ∧
    ∃ x ∈ T.row j, (T.sheet i).atPt (T.p x) ≠ 0

def Unique : Prop :=
  (∀ i j, T.P i = T.P j → i = j) ∧ (∀ i j, T.Q i = T.Q j → i = j)

set_option synthInstance.maxSize 5000
instance (i : Fin n) (vs : List ZVec) : Decidable (T.Local i vs) := by
  unfold Local tri
  dsimp only
  infer_instance

instance (b : Bool) (i j : Fin n) (h : Hint) : Decidable (T.Sep b i j h) := by
  unfold Sep
  infer_instance

instance (i j : Fin n) (h k : Hint) : Decidable (T.PairOK i j h k) := by
  unfold PairOK
  infer_instance

instance : Decidable T.Unique := by unfold Unique; infer_instance

end Table
end SmallLock
