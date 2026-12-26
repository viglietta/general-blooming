import SolverTriangularScale
import SolverWalkProduct

namespace Bridge.Workspace.Triangular
open Complexity Finset
open Emit (ones)

variable {X : Type} {s : X → Word} {d E m : X → ℕ} {P Q : X → ℕ → ℤ}

theorem comp_access (hd : Short s d) (hp : IntFamily s P) :
    Walk.Entries s (fun x => comp (d x) (P x)) := by
  intro Y u x i j hx hi hj
  have D := hd.lift x hx
  have zero := ExactInt.const u 0
  have shift := ExactInt.cond (hj.eq_bit hi.succ) (hp x hx D) zero
  have last := ExactInt.cond (hj.lt_bit D) (hp x hx hj).neg zero
  apply (ExactInt.cond (hi.succ.lt_bit D) shift
    (ExactInt.cond (hi.succ.eq_bit D) last zero)).change
  intro y
  simp [comp]

theorem matrix_access (hm : Space s (fun x => ones (m x))) (hd : Short s d)
    (he : Short s E) (hp : IntFamily s P) (hq : IntFamily s Q) :
    Walk.Entries s (fun x => wrap (m x) (imat (m x) (d x) (E x) (P x) (Q x))) := by
  intro Y u x i j hx hi hj
  let F (y : Y) (l : ℕ) := Q (x y) l * P (x y) (d (x y)) ^ (E (x y)-l) *
    Walk.pow (m (x y)) (comp (d (x y)) (P (x y))) l
      (i y % 2^m (x y)) (j y % 2^m (x y))
  have hf : IntFamily u F := by
    intro Z v y l hy hl
    have hz := hx.lift y hy
    have wm := hm.lift (x ∘ y) hz
    have modSize := Short.two_pow wm
    have de := hd.lift (x ∘ y) hz
    have base : IntFamily v (fun z => P (x (y z))) := hp.lift (x ∘ y) hz
    have coef := (base.get de).pow ((he.lift (x ∘ y) hz).sub hl)
    have matrix : Walk.Entries v (fun z => comp (d (x (y z))) (P (x (y z)))) :=
      comp_access (P:=fun z => P (x (y z))) de base
    have entry := matrix.power wm hl
      ((hi.lift y hy).rem modSize) ((hj.lift y hy).rem modSize)
      (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    exact ((hq (x ∘ y) hz hl).mul coef).mul entry
  exact hf.sum (he.lift x hx).succ

theorem branch_access (hm : Space s (fun x => ones (m x))) (hd : Short s d)
    (he : Short s E) (hp : IntFamily s P) (hq : IntFamily s Q) :
    IntFamily s (fun x => Walk.characteristic (m x)
      (wrap (m x) (imat (m x) (d x) (E x) (P x) (Q x)))) := by
  have matrix : Walk.Entries s (fun x => wrap (m x) (imat (m x) (d x) (E x) (P x) (Q x))) :=
    matrix_access (P:=P) (Q:=Q) hm hd he hp hq
  intro Y u x j hx hj
  exact matrix.char hm x hx hj

#print axioms branch_access
end Bridge.Workspace.Triangular
