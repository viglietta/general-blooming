import SolverTriangularMonic
import SolverTriangularLift

namespace Bridge.Workspace.Triangular.Fixed
open Complexity Rewrite FiniteDrawing.FiniteZero.Thom
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k H i L : X → ℕ}
    {d : X → ℕ → ℕ} {e : X → Powers} {c : X → Coefs}

theorem heads_access (hd : Columns s d) :
    Columns s (fun x => heads (d x)) := by
  intro Y u x j hx hj
  have two := Short.const u 2
  exact (Short.cond (hj.rem two).zero_bit (Short.const u 1)
    (hd x hx (hj.div two))).change fun _ => by simp [heads]

theorem scalars_access (hd : Columns s d) (he : FastPowers s e) (hc : Walk.Entries s c) :
    Walk.Entries s (fun x => scalars (d x) (e x) (c x)) := by
  intro Y u x j t hx hj ht
  have two := Short.const u 2
  have idx := hj.div two
  have r := he x hx idx ht idx
  have n := hd x hx idx
  have a := hc x hx idx ht
  have zero := ExactInt.const u 0
  apply (ExactInt.cond (hj.rem two).zero_bit
    (ExactInt.cond (r.eq_bit n) a zero) (ExactInt.cond (r.lt_bit n) a.neg zero)).change
  intro y
  simp [scalars]

theorem homogeneous_access (hH : Short s H) (hd : Columns s d) (he : FastPowers s e) :
    FastPowers s (fun x => homogeneous (H x) (d x) (e x)) := by
  intro Y u x i t j hx hi ht hj
  have two := Short.const u 2
  have zero := Short.const u 0
  have a := hi.div two
  have b := hj.div two
  have n := hd x hx a
  have r := (he x hx a ht a).rem n
  have q := he x hx a ht b
  have prior := Short.cond (hj.rem two).zero_bit ((hH.lift x hx).sub q) q
  have localExp := Short.cond (hi.rem two).zero_bit zero
    (Short.cond (hj.rem two).zero_bit ((n.sub (Short.const u 1)).sub r) r)
  apply (Short.cond (b.lt_bit a) prior (Short.cond (b.eq_bit a) localExp zero)).change
  intro y
  simp [homogeneous]

theorem triangular (hk : Space s (fun x => ones (k x))) (hH : Short s H) (hL : Short s L)
    (hd : Columns s d) (he : FastPowers s e) (hc : Walk.Entries s c)
    (hi : Short s i) (lt : ∀ x, i x < k x)
    (fmt : ∀ x, Format (k x) (H x) (L x) (d x) (e x)) :
    ∃ p : X → Poly, PolyAccess s p ∧ ∀ x, p x ≠ 0 ∧ natDegree (p x) ≤ bound (2*k x) (H x) ∧
      ∀ z : ℕ → ℝ, Solves (k x) (L x) (d x) (e x) (c x) z → (p x).eval (z (i x)) = 0 := by
  have n := (Space.unaryConst s 2).unaryMul hk
  have b := (Short.const s 2).mul hi
  have h1 : Columns s (fun x => heads (d x)) := heads_access hd
  have h2 : FastPowers s (fun x => homogeneous (H x) (d x) (e x)) := homogeneous_access hH hd he
  have h3 : Walk.Entries s (fun x => scalars (d x) (e x) (c x)) := scalars_access hd he hc
  obtain ⟨p,hp,spec⟩ := monic (d:=fun x => heads (d x))
    (e:=fun x => homogeneous (H x) (d x) (e x)) (c:=fun x => scalars (d x) (e x) (c x))
    n hH hL h1 h2 h3 b.succ b
    (fun x => by have := lt x; omega) (fun x => by have := lt x; omega) (fun x => (fmt x).shape)
  refine ⟨p,hp,fun x => ⟨(spec x).1,(spec x).2.1,?_⟩⟩
  intro z hz
  obtain ⟨a,nz,sol⟩ := (fmt x).convert hz
  exact (spec x).2.2 (pair a z) sol (by rw [pair_even]; exact nz _ (lt x))
    _ (by rw [pair_odd,pair_even])

#print axioms triangular
end Bridge.Workspace.Triangular.Fixed
