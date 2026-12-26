import SolverWingPatch

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

def pick (m : ℕ) (a : ℕ → ℕ → Prop) (i : ℕ) : ℕ :=
  if h : i < m then (choose m (fun u v => a u.val v.val) ⟨i,h⟩).val else 0

theorem pick_eq {m : ℕ} {a : ℕ → ℕ → Prop} {i j : ℕ} (p : i < m) (q : j < m)
    (h : pick m a i = pick m a j) : i = j := by
  rw [pick,pick,dite_eq_left p,dite_eq_left q] at h
  exact congrArg Fin.val ((choose m (fun u v => a u.val v.val)).injective (Fin.ext h))

variable {n : ℕ} (room : 26 ≤ n) (a : Fin n → Fin n → Prop)

def window (b u v : ℕ) : Prop :=
  ∃ i j : Fin n, i.val = b+u ∧ j.val = b+v ∧ a i j

theorem value (i : Fin n) :
    (send room a i).val = offset i + pick (length i) (window a (offset i)) (i.val - offset i) := by
  have eq : (fun u v : Fin (length i) => window a (offset i) u.val v.val) = square room a i := by
    funext u v
    apply propext
    constructor
    · rintro ⟨x,y,f,g,p⟩
      have xu : x = place room i u := Fin.ext f
      have yv : y = place room i v := Fin.ext g
      rw [xu,yv] at p
      exact p
    · exact fun p => ⟨place room i u,place room i v,rfl,rfl,p⟩
  have t : i.val - offset i < length i := (localIndex room i).isLt
  rw [pick,dite_eq_left t,eq]
  rfl

theorem injective : Function.Injective (send room a) := by
  intro i j h
  have g : group i = group j :=
    (stays room i _).symm.trans ((congrArg group h).trans (stays room j _))
  have b : offset i = offset j := congrArg (26 * ·) g
  have d : length i = length j := congrArg (width n) g
  have w := congrArg Fin.val h
  rw [value,value,b,d] at w
  have u := spec room i
  have v := spec room j
  have q := pick_eq (by omega) (by omega) (Nat.add_left_cancel w)
  exact Fin.ext (by omega)

def assignment := Equiv.ofBijective (send room a)
  (Finite.injective_iff_bijective.mp (injective room a))

#print axioms assignment
end
end TriangleTree.Comparisons.Local
