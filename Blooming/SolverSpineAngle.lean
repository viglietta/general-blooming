import SolverSpineShut

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

def size (f : Face) := area (edge f) (radial f)

def normPair (f g : Face) := Real.sqrt (size f * size g)

def cosine (f g : Face) := aligned f g / normPair f g

def sine (f g : Face) :=
  opening f g * Real.sqrt (sq (edge f)) / normPair f g

theorem sq_ge (v : Point) : 0 ≤ sq v := by
  unfold sq ip
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem edge_pos {f : Face} (h : 0 < size f) : 0 < sq (edge f) := by
  unfold size at h
  rw [lagrange] at h
  have p : 0 < sq (edge f) * sq (radial f) :=
    (sq_nonneg _).trans_lt (sub_pos.mp h)
  exact pos_of_mul_pos_left p (sq_ge _)

variable {f g : Face} {ι : Type} {P : ι → Face} {i j : ι}

theorem norm_pos (a : 0 < size f) (b : 0 < size g) : 0 < normPair f g :=
  Real.sqrt_pos.mpr (mul_pos a b)

theorem cosine_pos (a : 0 < size f) (b : 0 < size g) :
    0 < cosine f g ↔ 0 < aligned f g := by
  rw [cosine,lt_div_iff₀ (norm_pos a b),zero_mul]

theorem sine_pos (a : 0 < size f) (b : 0 < size g) :
    0 < sine f g ↔ 0 < opening f g := by
  rw [sine,lt_div_iff₀ (norm_pos a b),zero_mul]
  exact ⟨fun h => pos_of_mul_pos_left h (Real.sqrt_nonneg _),
    fun h => mul_pos h (Real.sqrt_pos.mpr (edge_pos a))⟩

theorem sine_zero (a : 0 < size f) (b : 0 < size g) :
    sine f g = 0 ↔ opening f g = 0 := by
  rw [sine,div_eq_iff (norm_pos a b).ne',zero_mul]
  exact ⟨fun e => (mul_eq_zero.mp e).resolve_right (Real.sqrt_pos.mpr (edge_pos a)).ne',
    fun e => by rw [e,zero_mul]⟩

theorem Hinge.edge_eq (h : Hinge P i j) : edge (P j) = edge (P i) := by
  rw [edge,edge,h.lo,h.hi]

theorem Hinge.unit (h : Hinge P i j) (a : 0 < size (P i)) (b : 0 < size (P j)) :
    cosine (P i) (P j) ^ 2 + sine (P i) (P j) ^ 2 = 1 := by
  rw [cosine,sine,div_pow,div_pow,← add_div,mul_pow,Real.sq_sqrt (sq_ge _)]
  apply (div_eq_iff (pow_ne_zero 2 (norm_pos a b).ne')).mpr
  rw [one_mul,normPair,Real.sq_sqrt (mul_pos a b).le,size,size,h.edge_eq]
  exact circle _ _ _

theorem Hinge.at_zero (h : Hinge P i j) (a : 0 < size (P i)) (b : 0 < size (P j))
    (c : 0 < cosine (P i) (P j)) (d : sine (P i) (P j) = 0) : Shut P :=
  h.shut a ((cosine_pos a b).mp c) ((sine_zero a b).mp d)

end TriangleTree.Book.Spine
