import CompilePivot
import CoordAffine

namespace FiniteDrawing.Compile
open Sweep SaddleShell Occurrence
variable {m n : ℕ} {V : Type}
abbrev Tri (A : Type) := A × A × A
def xyz {A : Type} (v : A → ℝ) (p : Tri A) : Point := (v p.1,v p.2.1,v p.2.2)
abbrev Corn (V : Type) := Tri (Poly V)
abbrev Mark (V : Type) (n : ℕ) := Tri (Line V n)
def pairRow {A : Type} (p q : Tri A) (one : A) : Fin 7 → A :=
  ![p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2,one]

def graphTest (a y : Fin m → Corn V) (P X : Mark V n) : Block V n :=
  .neg (search 7 (fun i => pairRow (a i) (y i) (.lit 1)) (pairRow P X (.const (.lit 1))))

def plane (u : Env 7) : Point := (u 0,u 1,u 2)
def other (u : Env 7) : Point := (u 3,u 4,u 5)
def coeff (c d : Point) (b : ℝ) := pairRow c d b

theorem pairValue {A : Type} (v : A → ℝ) (p q : Tri A) (one : A)
    (h : v one = 1) (u : Env 7) :
    dot (fun i => v (pairRow p q one i)) u =
      Separation.eval (plane u) (u 6) (xyz v p) + Separation.eval (other u) 0 (xyz v q) := by
  simp [dot,Fin.sum_univ_succ,pairRow,plane,other,xyz,Separation.eval,h]
  ring

variable (z : V → ℝ) (w : Env n)
@[simp] theorem graph_ok (a y : Fin m → Corn V) (P X : Mark V n) :
    holds (Line.ev z w) (graphTest a y P X) ↔
      Separation.Graph (fun i => xyz (Poly.ev z) (a i)) (fun i => xyz (Poly.ev z) (y i))
        (xyz (Line.ev z w) P) (xyz (Line.ev z w) X) := by
  have e : Poly.ev z (.lit 1) = 1 := by simp [Poly.ev]
  have f : Line.ev z w (.const (.lit 1)) = 1 := by simp [e]
  simp only [graphTest,neg_ok,search_ok,hasSep,pairValue _ _ _ _ e,pairValue _ _ _ _ f]
  constructor
  · intro h c d b g
    by_contra! o
    apply h
    refine ⟨coeff c d b,?_⟩
    change (∀ i, 0 ≤ Separation.eval c b _ + Separation.eval d 0 _) ∧
      Separation.eval c b _ + Separation.eval d 0 _ < 0
    exact ⟨g,o⟩
  · rintro h ⟨u,g,o⟩
    exact o.not_ge (h _ _ _ g)

def insideTest (a : Fin m → Corn V) (P : Mark V n) : Block V n :=
  graphTest a (fun _ => (.lit 0,.lit 0,.lit 0)) P
    (.const (.lit 0),.const (.lit 0),.const (.lit 0))

@[simp] theorem inside_ok (a : Fin m → Corn V) (P : Mark V n) :
    holds (Line.ev z w) (insideTest a P) ↔
      ∀ c b, (∀ j, 0 ≤ Separation.eval c b (xyz (Poly.ev z) (a j))) →
        0 ≤ Separation.eval c b (xyz (Line.ev z w) P) := by
  rw [insideTest,graph_ok]
  have zero (d : Point) : Separation.eval d 0 (0,0,0) = 0 := by simp [Separation.eval]
  simp only [Separation.Graph,xyz,Line.const_ev,Poly.ev,Int.cast_zero,zero,add_zero]
  simp

def agree (P Q : Mark V n) : Block V n :=
  .both (eq (P.1.sub Q.1)) (.both (eq (P.2.1.sub Q.2.1)) (eq (P.2.2.sub Q.2.2)))

@[simp] theorem agree_ok (P Q : Mark V n) :
    holds (Line.ev z w) (agree P Q) ↔ xyz (Line.ev z w) P = xyz (Line.ev z w) Q := by
  simp [agree,xyz,sub_eq_zero]

def sq (p : Poly V) := p.mul p
def distance (p q : Corn V) :=
  ((sq (p.1.sub q.1)).add (sq (p.2.1.sub q.2.1))).add (sq (p.2.2.sub q.2.2))
@[simp] theorem distance_ok (p q : Corn V) :
    Poly.ev z (distance p q) = sqDist (xyz (Poly.ev z) p) (xyz (Poly.ev z) q) := by
  simp [distance,sq,Poly.ev,xyz,sqDist,pow_two]
#print axioms graph_ok
end FiniteDrawing.Compile
