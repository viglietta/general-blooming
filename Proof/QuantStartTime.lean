import QuantGridStart

namespace PairedInteger
open Complexity SaddleMount ExplicitNormal EffectivePlane TrianglePair Approx Approx.Grid Approx.Quant

variable {X : Type} {s : X → Word} {a b c d t x : X → V} {B p H k : X → ℕ}

theorem PlaneQ.firstPlane (fa : VecQ s a) (fb : VecQ s b) (fx : VecQ s x)
    (ft : VecQ s t) (h : Tally s k) :
    PlaneQ s (fun i => firstPlane (a i) (b i) (x i) (t i) (k i)) :=
  let u := (fa.axis fb fx h).free
  PlaneQ.mk u (ft.dot u)

theorem TripleQ.firstMeet (fa : VecQ s a) (fb : VecQ s b) (fc : VecQ s c)
    (fx : VecQ s x) (h : Tally s k) :
    TripleQ s (fun i => firstMeet (a i) (b i) (c i) (x i) (k i)) :=
  TripleQ.mk (PlaneQ.firstPlane fa fb fx fx h) (PlaneQ.firstPlane fa fc fx fa h)
    (PlaneQ.firstPlane fb fc fx fb h)

theorem BoundaryQ.firstBoundary (fa : VecQ s a) (fb : VecQ s b) (fc : VecQ s c)
    (fd : VecQ s d) (h : Tally s k) :
    BoundaryQ s (fun i => firstBoundary (a i) (b i) (c i) (d i) (k i)) :=
  let l := TripleQ.firstMeet fa fd fc fb h
  let r := TripleQ.firstMeet fa fd fb fc h
  BoundaryQ.mk fa l.point r.point fd l.left.normal r.left.normal l.right.normal r.right.normal

theorem Tally.marginBits (u : Tally s B) (v : Tally s p) :
    Tally s (fun i => marginBits (B i) (p i)) :=
  ((Tally.const s 6).mul (u.add (Tally.const s 3))).add ((Tally.const s 6).mul v)

theorem Tally.stableAllowance (u : Tally s B) (v : Tally s p) (w : Tally s H) :
    Tally s (fun i => stableAllowance (B i) (p i) (H i)) :=
  let t := (((Tally.const s 3).mul v).add ((Tally.const s 2).mul (u.add (Tally.const s 2)))).add
    (Tally.const s 9)
  let c := (((Tally.const s 4).mul (u.marginBits v)).add
    ((Tally.const s 2).mul (u.add (Tally.const s 3)))).add (Tally.const s 20)
  (t.add (Tally.const s 2)).add (w.mul c)

theorem Tally.initialBits (h : Tally s k) (u : Tally s B) (v : Tally s p) :
    Tally s (fun i => initialBits (k i) (B i) (p i)) :=
  (((h.add (u.marginBits v)).add (Tally.const s 3)).add (u.add (Tally.const s 3))).add
    (Tally.const s 5)

theorem BoundaryQ.stable (fa : VecQ s a) (fb : VecQ s b) (fc : VecQ s c) (fd : VecQ s d)
    (u : Tally s B) (v : Tally s p) (w : Tally s H) :
    BoundaryQ s (fun i => Approx.Quant.firstBoundary (a i) (b i) (c i) (d i)
      (initialBits (stableAllowance (B i) (p i) (H i)) (B i) (p i))) :=
  BoundaryQ.firstBoundary fa fb fc fd ((u.stableAllowance v w).initialBits u v)

#print axioms BoundaryQ.stable
end PairedInteger
