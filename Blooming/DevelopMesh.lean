import DevelopPath
import CompilePolynomial

namespace SaddleMount.Develop
open ExplicitNormal EffectivePlane ExplicitFile
open FiniteDrawing Complexity

structure Panel where
  corners : List V
  path : List Hinge
  plane : Plane

def Panel.valid (r : Panel) (origin : V) :=
  Route origin r.path r.plane ∧ ∀ p ∈ r.corners, onPlane r.plane p
def Panel.fits (r : Panel) (k d m : ℕ) :=
  r.path.length ≤ d ∧ r.corners.length ≤ m ∧
  (∀ h ∈ r.path, Hinge.small h k) ∧ (∀ p ∈ r.corners, Bound k p)

def row (o : V) (r : Panel) : List Entry := r.corners.map fun p => (p,place o r.path p)
def mesh (o : V) (rs : List Panel) : Mesh := rs.map (row o)
def word (o : V) (rs : List Panel) := Binary.code (make (mesh o rs))

variable {o : V} {rs : List Panel} {k d m : ℕ}
theorem row_ok {r : Panel} (h : r.valid o) :
    (∀ p ∈ row o r, p.2.2.2 = 0) ∧
    (∀ p ∈ row o r, ∀ q ∈ row o r, distSq p.2 q.2 = distSq p.1 q.1) := by
  constructor
  · intro p hp
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hp
    exact aligned h.1 (h.2 _ hm)
  intro p hp q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hq
  exact isometry h.1 p q

theorem within {q : ℚ} {x : V} (h : Bound k x) (hx : q ∈ components x) :
    q.num.natAbs ≤ 2^k ∧ q.den ≤ 2^k := by
  simp only [components,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact reduced h.1
  · exact reduced h.2.1
  · exact reduced h.2.2

theorem bit_height (ho : Bound k o) (ok : ∀ r ∈ rs, Panel.fits r k d m) :
    ExplicitFile.fits (mesh o rs) (budget k d) := by
  intro x hx
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,_,g,u⟩ := ok r hr
  rcases List.mem_append.mp hx with h|h
  · exact within ((u p hp).mono (show k ≤ budget k d by unfold budget; omega)) h
  exact within (place_limit g (u p hp) ho a) h

theorem length_le (ok : ∀ r ∈ rs, Panel.fits r k d m) :
    (scalars (mesh o rs)).length ≤ 6*rs.length*m := by
  have each (r : Panel) : ((row o r).flatMap fun e =>
      components e.1 ++ components e.2).length = 6*r.corners.length := by
    unfold row
    induction r.corners with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.mul_succ]
      rw [Nat.add_comm]
      rfl
  induction rs with
  | nil => simp [scalars,mesh]
  | cons r t ih =>
    have step := ih fun s h => ok s (List.mem_cons_of_mem _ h)
    have le := Nat.mul_le_mul_left 6 (ok r (by simp)).2.1
    simp only [scalars,mesh,List.map_cons,List.flatten_cons,List.flatMap_append,List.length_append,
      each,List.length_cons,Nat.mul_succ,add_mul] at step ⊢
    omega

def cap (n m d k : ℕ) :=
  let b := budget k d
  let u := b + b*(6*n*m) + 1
  n * (2*(m*(2*(15*(2*u+4)+7)+1))+1)

theorem output_length (ho : Bound k o) (ok : ∀ r ∈ rs, Panel.fits r k d m) :
    (word o rs).length ≤ cap rs.length m d k := by
  have hl (l) (h : l ∈ mesh o rs) : List.length l ≤ m := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    simpa [row] using (ok r hr).2.1
  have le := Nat.mul_le_mul_left (budget k d) (length_le (o:=o) ok)
  apply (file_bound (bit_height ho ok) hl).trans
  rw [show (mesh o rs).length = rs.length by simp [mesh]]
  unfold cap bits
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (by omega))) _)

theorem answer (r : SaddleShell.ContactPolicy) (s : Bool) (o : V) (rs : List Panel) :
    Occurrence.Affine.onWord r s (word o rs) ↔ feasible (meshData (mesh o rs)) r s :=
  integer_iff _ _ _
open PolynomialBound
theorem cap_poly {a b c e : ℕ → ℕ} (ha : PolynomialBound a) (hb : PolynomialBound b)
    (hc : PolynomialBound c) (he : PolynomialBound e) :
    PolynomialBound (fun n => cap (a n) (b n) (c n) (e n)) := by
  have one := constant 1
  have two := constant 2
  have h := (((constant 6).mul he).add one).add (hc.mul (((constant 78).mul he).add (constant 50)))
  have u := (h.add (h.mul (((constant 6).mul ha).mul hb))).add one
  have z := ((constant 15).mul ((two.mul u).add (constant 4))).add (constant 7)
  exact ha.mul ((two.mul (hb.mul ((two.mul z).add one))).add one)

theorem polynomial_file {rs : Word → List Panel} {o : Word → V} {k d m : ℕ → ℕ}
    (depth : PolynomialBound d) (size : PolynomialBound m) (height : PolynomialBound k)
    (count : ∀ w, (rs w).length ≤ m (List.length w))
    (ho : ∀ w, Bound (k w.length) (o w))
    (ok : ∀ w, ∀ r ∈ rs w, Panel.fits r (k w.length) (d w.length) (m w.length)) :
    ∃ p, PolynomialBound p ∧ ∀ w, (word (o w) (rs w)).length ≤ p (List.length w) := by
  refine ⟨_,cap_poly size size depth height,fun w => ?_⟩
  apply (output_length (ho w) (ok w)).trans
  have len := count w
  unfold cap
  apply Nat.mul_le_mul len
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_left (budget (k w.length) (d w.length))
    (Nat.mul_le_mul_right (m w.length) (Nat.mul_le_mul_left 6 len))
  omega

#print axioms row_ok
#print axioms polynomial_file
#print axioms output_length
#print axioms answer
end SaddleMount.Develop
