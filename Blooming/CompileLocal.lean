import CompileNodes

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit
open SectionE.RegisteredPairMaps
open LeanCanny LeanCanny.ETR LeanCanny.Connectivity

def sub (u v : Word) := two 2 u (two 3 (one 0 (integerBits (token (-1)))) v)
def square (u : Word) := two 3 u u
def dist (u v : Tri Word) := two 2 (two 2 (square (sub u.1 v.1))
  (square (sub u.2.1 v.2.1))) (square (sub u.2.2 v.2.2))
def compare3 (u v : Tri Word) := two 4 (one 1 (sub u.1 v.1))
  (two 4 (one 1 (sub u.2.1 v.2.1)) (one 1 (sub u.2.2 v.2.2)))

variable {a b : Word → Word} {u v : Word → Tri Word}

def Fast3 (u : Word → Tri Word) := PolyTime (fun w => (u w).1) ∧
  PolyTime (fun w => (u w).2.1) ∧ PolyTime (fun w => (u w).2.2)

theorem sub_poly (x : PolyTime a) (y : PolyTime b) : PolyTime (fun w => sub (a w) (b w)) :=
  two_poly 2 x (two_poly 3 (const_poly _) y)
theorem square_poly (x : PolyTime a) : PolyTime (fun w => square (a w)) := two_poly 3 x x
theorem dist_poly (x : Fast3 u) (y : Fast3 v) : PolyTime (fun w => dist (u w) (v w)) :=
  two_poly 2 (two_poly 2 (square_poly (sub_poly x.1 y.1)) (square_poly (sub_poly x.2.1 y.2.1)))
    (square_poly (sub_poly x.2.2 y.2.2))
theorem compare_poly (x : Fast3 u) (y : Fast3 v) : PolyTime (fun w => compare3 (u w) (v w)) :=
  two_poly 4 (one_poly 1 (sub_poly x.1 y.1)) (two_poly 4 (one_poly 1 (sub_poly x.2.1 y.2.1))
    (one_poly 1 (sub_poly x.2.2 y.2.2)))
theorem Fast3.comp (h : Fast3 u) (g : PolyTime a) : Fast3 (fun w => u (a w)) :=
  ⟨h.1.comp g,h.2.1.comp g,h.2.2.comp g⟩

def slotPair (w : Word) := pairWords (firstWord (firstWord w)) (secondWord w)
theorem slotPair_poly : PolyTime slotPair :=
  pair_poly (firstWord_polyTime.comp firstWord_polyTime) secondWord_polyTime

def sideDist (u : Word → Tri Word) (w : Word) := dist (u (firstWord w)) (u (slotPair w))
def rigid (u v : Word → Tri Word) (w : Word) := one 1 (sub (sideDist u w) (sideDist v w))
theorem side_poly (h : Fast3 u) : PolyTime (sideDist u) :=
  dist_poly (h.comp firstWord_polyTime) (h.comp slotPair_poly)
theorem rigid_poly (h : Fast3 u) (g : Fast3 v) : PolyTime (rigid u v) :=
  one_poly 1 (sub_poly (side_poly h) (side_poly g))

variable {V : Type} {n : ℕ} (e : V ≃ Fin n)
def tripleBits (p : Corn V) := (term e p.1,term e p.2.1,term e p.2.2)
theorem sub_ok (p q : Poly V) : sub (term e p) (term e q) = term e (p.sub q) := by
  rw [sub,lit e,prod,plus]
  rfl
theorem sq_ok (p : Poly V) : square (term e p) = term e (sq p) := prod e p p
theorem dist_ok (p q : Corn V) : dist (tripleBits e p) (tripleBits e q) = term e (distance p q) := by
  simp only [dist,tripleBits,sub_ok,sq_ok,plus,distance]
theorem eq_ok (p q : Poly V) : one 1 (sub (term e p) (term e q)) = form e (eq (p.sub q)) := by
  rw [sub_ok]
  exact atom e _ true
theorem compare_ok (p q : Corn V) :
    compare3 (tripleBits e p) (tripleBits e q) = form e
      (.both (eq (p.1.sub q.1)) (.both (eq (p.2.1.sub q.2.1)) (eq (p.2.2.sub q.2.2)))) := by
  simp only [compare3,tripleBits,eq_ok,both]

def addr (w : Word) (i : ℕ) := pairWords w (ones i)
theorem rigid_ok {w : Word} {k : ℕ} {p q : Fin k → Corn V}
    (x : ∀ i, u (addr w i.val) = tripleBits e (p i))
    (y : ∀ i, v (addr w i.val) = tripleBits e (q i)) (i j : Fin k) :
    rigid u v (addr (addr w i.val) j.val) = form e
      (eq ((distance (p i) (p j)).sub (distance (q i) (q j)))) := by
  have a : firstWord (addr (addr w i.val) j.val) = addr w i.val := firstWord_pair _ _
  have b : slotPair (addr (addr w i.val) j.val) = addr w j.val := by
    simp [slotPair,addr]
  rw [rigid,sideDist,sideDist,a,b,x,x,y,y,dist_ok,dist_ok,eq_ok]

#print axioms rigid_ok
#print axioms rigid_poly
end FiniteDrawing.Compile.Serial
