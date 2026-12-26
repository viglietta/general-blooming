import GridAnchoredBuild
import GridTimeList

namespace PairedInteger
open Complexity SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx Grid.Anchored
open FiniteDrawing.Compile.Serial (Computes)

def asVector (u : Grid.I) : V := (u.1,u.2.1,u.2.2)

variable {X : Type} {s : X → Word} {k b B i j : X → ℕ}
  {u v a c d f : X → Grid.I} {x : X → V}

theorem VecQ.coarsePoint (h : VecQ s x) (t : Tally s b) :
    VecQ s (fun r => asVector (Grid.coarse (b r) (lift (x r)))) := by
  have m := t.binaryPower
  apply (VecQ.mk (m.mul h.x).whole (m.mul h.y).whole (m.mul h.z).whole).change
  intro r
  simp only [whole_floor,asVector,Grid.coarse,lift,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

theorem VecQ.integerGrid (h : VecQ s (fun r => asVector (u r))) (t : Tally s b) :
    VecQ s (fun r => Grid.grid (b r) (u r)) :=
  VecQ.mk (h.x.div t.binaryPower) (h.y.div t.binaryPower) (h.z.div t.binaryPower)

theorem VecQ.integerMix (h : VecQ s (fun r => asVector (u r)))
    (l : VecQ s (fun r => asVector (v r))) (t : Tally s b) :
    VecQ s (fun r => asVector (mix (b r) (u r) (v r))) := by
  apply ((h.smul (t.binaryPower.sub (Q.const s 1))).add l).change
  intro r
  simp [asVector,mix,Grid.Anchored.base]

theorem Tally.binomialTwo (h : Tally s i) :
    Q s (fun r => (bin₂ (i r):ℚ)) := by
  apply ((h.asRat.mul (h.asRat.sub (Q.const s 1))).div (Q.const s 2)).change
  intro r
  apply congrArg qcode
  apply Rat.cast_injective (α:=ℝ)
  simp [bin₂_eq]

theorem Tally.binomialThree (h : Tally s i) :
    Q s (fun r => (bin₃ (i r):ℚ)) := by
  apply (((h.asRat.mul (h.asRat.sub (Q.const s 1))).mul
    (h.asRat.sub (Q.const s 2))).div (Q.const s 6)).change
  intro r
  apply congrArg qcode
  apply Rat.cast_injective (α:=ℝ)
  simp [bin₃_eq]

theorem VecQ.polynomialPoint (ha : VecQ s (fun r => asVector (a r)))
    (hf : VecQ s (fun r => asVector (f r))) (hc : VecQ s (fun r => asVector (c r)))
    (hd : VecQ s (fun r => asVector (d r))) (t : Tally s i) :
    VecQ s (fun r => asVector (polynomial (a r) (f r) (c r) (d r) (i r))) := by
  have p := (t.asRat.sub ((Q.const s 2).mul t.binomialTwo)).add
    ((Q.const s 3).mul t.binomialThree)
  have q := t.binomialTwo.sub ((Q.const s 3).mul t.binomialThree)
  apply (ha.add ((((hf.sub ha).smul p).add ((hc.sub ha).smul q)).add
    ((hd.sub ha).smul t.binomialThree))).change
  intro r
  simp [asVector,polynomial]

theorem Tally.anchorPower (g : Tally s B) (t : Tally s b) (l : Tally s k) :
    Tally s (fun r => exponent (B r) (b r) (k r)) :=
  let z := (((g.add (Tally.const s 1)).add t).add
    ((Tally.const s 3).mul (l.add (Tally.const s 2)))).add (Tally.const s 3)
  ((Tally.const s 3).mul (z.add (Tally.const s 1))).add (Tally.const s 4)

theorem VecQ.anchored {A F C D : X → V}
    (ha : VecQ s A) (hf : VecQ s F) (hc : VecQ s C) (hd : VecQ s D) (hx : VecQ s x)
    (g : Tally s B) (t : Tally s b) (l : Tally s k) (n : Tally s i) :
    VecQ s (fun r => point (B r) (b r) (k r) (lift (A r)) (lift (F r)) (lift (C r))
      (lift (D r)) (lift (x r)) (i r)) := by
  have u := (ha.coarsePoint t).polynomialPoint (hf.coarsePoint t)
    (hc.coarsePoint t) (hd.coarsePoint t) n
  have e := g.anchorPower t l
  exact ((hx.coarsePoint t).integerMix u e).integerGrid (t.add e)

theorem Tally.test {a b : X → ℕ} (ha : Tally s a) (hb : Tally s b)
    (l : Tally s i) (r : Tally s j) :
    Tally s (fun x => if a x = b x then i x else j x) := by
  apply ((ha.asRat.eq hb.asRat).choose l r).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,Nat.cast_inj,apply_ite Bridge.Emit.ones]

theorem Tally.index {m : X → ℕ} {a b c d u : ∀ x, Fin (m x)}
    (ha : Tally s (fun r => (a r).val)) (hb : Tally s (fun r => (b r).val))
    (hc : Tally s (fun r => (c r).val)) (hd : Tally s (fun r => (d r).val))
    (hu : Tally s (fun r => (u r).val)) :
    Tally s (fun r => Grid.Anchored.index (a r) (b r) (c r) (d r) Fin.val (u r)) := by
  have p := hu.test hd (Tally.const s 3) (hu.add (Tally.const s 4))
  have q := hu.test hc (Tally.const s 2) p
  apply (hu.test ha (Tally.const s 0) (hu.test hb (Tally.const s 1) q)).change
  intro r
  simp only [Grid.Anchored.index,Fin.val_inj]

#print axioms VecQ.anchored
#print axioms Tally.index
end PairedInteger
