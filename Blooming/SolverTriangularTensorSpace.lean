import SolverTriangularTensorLaw
import SolverTriangularMachine
import SolverRewriteSpace
import SolverWeightFamily

namespace Bridge.Workspace.Triangular.Tensor
open Complexity Finset Rewrite
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n m E R i j : X → ℕ}
    {p : X → Rows ℤ} {q : X → ℕ → ℤ} {d e : X → ℕ → ℕ}

def NatRow (s : X → Word) (f : X → ℕ → ℕ) :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → Short u (fun y => f (x y) (i y))

theorem tensor_space (hn : Short s n) (hm : Space s (fun x => ones (m x))) (hE : Short s E)
    (hd : NatRow s d) (he : NatRow s e) (hp : Walk.Entries s p)
    (hi : Short s i) (hj : Short s j) :
    ExactInt s (fun x => intTensor (n x) (m x) (E x) (d x) (e x) (p x) (i x) (j x)) := by
  let part (x : X) (l : ℕ) :=
    p x l (d x l) ^ (E x-e x l) * Walk.pow (m x) (comp (d x l) (p x l)) (e x l)
      (Radix.get (2^m x) (i x) l) (Radix.get (2^m x) (j x) l)
  have data : IntFamily s part := by
    intro Y t x l ctx hl
    have cap := hd x ctx hl
    have off := he x ctx hl
    have width := hm.lift x ctx
    have rad := Short.two_pow width
    have line : IntFamily t (fun y => p (x y) (l y)) := by
      intro Z u y a hy ha
      exact hp (x ∘ y) (ctx.lift y hy) (hl.lift y hy) ha
    have mat : Walk.Entries t (fun y => comp (d (x y) (l y)) (p (x y) (l y))) :=
      comp_access (P:=fun y => p (x y) (l y)) cap line
    have term := mat.power width off (rad.radixGet (hi.lift x ctx) hl)
      (rad.radixGet (hj.lift x ctx) hl)
      (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    exact ((line.get cap).pow ((hE.lift x ctx).sub off)).mul term
  exact data.prod hn

theorem matrix_space {e : X → Rows ℕ} (hn : Short s n) (hm : Space s (fun x => ones (m x)))
    (hE : Short s E) (hR : Short s R) (hd : NatRow s d)
    (he : FastPowers s (fun x _ => e x)) (hp : Walk.Entries s p) (hq : IntFamily s q) :
    Walk.Entries s (fun x => intMatrix (n x) (m x) (E x) (R x) (d x) (e x) (p x) (q x)) := by
  intro Y t x i j ctx hi hj
  let part y l := q (x y) l * intTensor (n (x y)) (m (x y)) (E (x y)) (d (x y))
    (e (x y) l) (p (x y)) (i y) (j y)
  have data : IntFamily t part := by
    intro Z u y l hy hl
    have pair := ctx.lift y hy
    have deg : NatRow u (fun z => d ((x ∘ y) z)) := by
      intro V w z a hz ha
      exact hd ((x ∘ y) ∘ z) (pair.lift z hz) ha
    have exp : NatRow u (fun z => e ((x ∘ y) z) (l z)) := by
      intro V w z a hz ha
      exact he ((x ∘ y) ∘ z) (pair.lift z hz) (Short.const w 0) (hl.lift z hz) ha
    have entries : Walk.Entries u (fun z => p ((x ∘ y) z)) := by
      intro V w z a b hz ha hb
      exact hp ((x ∘ y) ∘ z) (pair.lift z hz) ha hb
    exact (hq (x ∘ y) pair hl).mul
      (tensor_space (d:=fun z => d ((x ∘ y) z)) (p:=fun z => p ((x ∘ y) z))
        (e:=fun z => e ((x ∘ y) z) (l z))
        (hn.lift (x ∘ y) pair) (hm.lift (x ∘ y) pair) (hE.lift (x ∘ y) pair)
        deg exp entries (hi.lift y hy) (hj.lift y hy))
  exact data.sum (hR.lift x ctx)

#print axioms matrix_space
end Bridge.Workspace.Triangular.Tensor
