import DevelopSurface

namespace SaddleMount.Develop.Surface
open ExplicitNormal EffectivePlane FiniteDrawing Complexity
open LeanCanny.Connectivity SaddleShell PolynomialBound

def panels (fs : List Face) := fs.map Face.panel
def data (o : V) (fs : List Face) := mesh o (panels fs)
def integerWord (o : V) (fs : List Face) := word o (panels fs)
def queryWord (r : ContactPolicy) (s : Bool) (o : V) (fs : List Face) :=
  Compile.compile r s (integerWord o fs)

theorem exact_answer (r : ContactPolicy) (s : Bool) (o : V) (fs : List Face) :
    (pointLanguage (queryWord r s o fs) ↔ Occurrence.Affine.onWord r s (integerWord o fs)) ∧
    (Occurrence.Affine.onWord r s (integerWord o fs) ↔
      ExplicitFile.feasible (ExplicitFile.meshData (data o fs)) r s) :=
  ⟨Compile.compile_ok _ _ _,answer _ _ _ _⟩

theorem geometry {o : V} {fs : List Face} (ok : ∀ a ∈ fs, Face.sound a o) :
    ∀ l ∈ data o fs, (∀ p ∈ l, p.2.2.2 = 0) ∧
      (∀ p ∈ l, ∀ q ∈ l, distSq p.2 q.2 = distSq p.1 q.1) := by
  intro l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  exact row_ok (valid (ok f hf))

theorem corner_poly {k N : ℕ → ℕ} (h : PolynomialBound k) (g : PolynomialBound N) :
    PolynomialBound (fun n => cornerBits (k n) (N n)) :=
  ((constant 30).mul ((g.pow 18).mul (h.add (constant 1)))).add (constant 10)

theorem both_lengths (r : ContactPolicy) (s : Bool)
    {fs : Word → List Face} {o : Word → V} {k N d m : ℕ → ℕ}
    (depth : PolynomialBound d) (size : PolynomialBound m)
    (height : PolynomialBound k) (span : PolynomialBound N)
    (count : ∀ w, (fs w).length ≤ m (List.length w))
    (ho : ∀ w, Bound (k w.length) (o w))
    (positive : ∀ n, 1 ≤ N n)
    (ok : ∀ w, ∀ a ∈ fs w, Face.fits a (k w.length) (N w.length) (d w.length) (m w.length)) :
    ∃ p, PolynomialBound p ∧ ∀ w : Word,
      (integerWord (o w) (fs w)).length + (queryWord r s (o w) (fs w)).length ≤ p w.length := by
  have origin (w : Word) : Bound (cornerBits (k w.length) (N w.length)) (o w) := by
    have e := Nat.mul_le_mul_right (k w.length+1)
      (Nat.pow_le_pow_left (positive w.length) 18)
    rw [one_pow,one_mul] at e
    apply (ho w).mono
    unfold cornerBits planeBits
    omega
  obtain ⟨p,hp,u⟩ := polynomial_file (rs:=fun w => panels (fs w))
    depth size (corner_poly height span)
    (fun w => by simpa [panels] using count w) origin (by
      intro w a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact panel_limit (ok w b hb))
  obtain ⟨q,⟨c,l,z⟩,v⟩ := Compile.polynomial_length r s
  refine ⟨_,hp.add ((power c l).comp hp),fun w => Nat.add_le_add (u w) ?_⟩
  exact (v (integerWord (o w) (fs w))).trans ((z _).trans (powerBound_mono _ _ (u w)))

#print axioms geometry
#print axioms exact_answer
#print axioms both_lengths
end SaddleMount.Develop.Surface
