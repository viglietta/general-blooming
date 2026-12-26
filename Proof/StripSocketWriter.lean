import StripSocketAll

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.Strip.Source (explicit_scale)

variable {X : Type} {s : X → Word}

open FiniteDrawing.Binary (pack)
open SaddleMount.Strip.Source (wire)
open SaddleMount.Strip.Source (rootPlane)
open SaddleMount.EffectivePlane (meet rear)
open Socket

theorem extent_time {p : X → Vec} (h : VecQ s p) :
    Tally s (fun i => extent (p i)) := Tally.length (h.dot h)

theorem inverse_time {r : X → ℚ} (h : Q s r) :
    Tally s (fun i => inverse (r i)) := Tally.length ((Q.const s 1).div h.abs)

theorem budget_time {a b n : X → Plane} {p x : X → Vec}
    (A : PlaneQ s a) (B : PlaneQ s b) (N : PlaneQ s n)
    (P : VecQ s p) (W : VecQ s x) :
    Tally s (fun i => budget (a i) (b i) (n i) (p i) (x i)) := by
  have h := ((extent_time A.normal).add (extent_time B.normal)).add (extent_time N.normal)
  have u := (h.add (extent_time P)).add (extent_time W)
  exact (u.add (inverse_time (A.det B N))).add (inverse_time (W.dot A.normal))

theorem allowance_time {z : X → Bracket} (h : Cost s z) :
    Tally s (fun i => allowance (z i)) :=
  (budget_time h.a h.blade h.before h.p (h.x.sub h.p)).add
    (budget_time h.a h.blade h.after h.q (h.y.sub h.q))

def endFile (a b n : Plane) (x : Vec) (k : ℕ) :=
  let A := rootPlane a k
  let B := rootPlane b k
  let C := entering a n k
  let D := leaving a b n x k
  pairWords (planeCode C) (pairWords (planeCode D)
    (pairWords (vcode (meet A B C)) (vcode (rear A B C (-(Socket.width k)^2)))))

def pairFile (z : Bracket) (k : ℕ) :=
  pairWords (planeCode (rootPlane z.b k))
    (pairWords (endFile z.a z.b z.before (z.x-z.p) k)
      (endFile z.a z.b z.after (z.y-z.q) k))

theorem end_time {a b n : X → Plane} {x : X → Vec} {k : X → ℕ}
    (A : PlaneQ s a) (B : PlaneQ s b) (N : PlaneQ s n)
    (W : VecQ s x) (h : Tally s k) :
    Computes s (fun i => endFile (a i) (b i) (n i) (x i) (k i)) := by
  have e := A.rootPlane h
  have f := B.rootPlane h
  have t := h.stripParameter
  have c := e.stripFresh (e.tangentPlane N h) t
  have u := ((Q.const s 2).mul t).div ((t.pow 2).add (Q.const s 1))
  have d := e.attach f c W u h
  exact c.pair (d.pair ((e.meet f c).pair (e.rear f c (t.stripSpan.pow 2).neg)))

theorem pair_time {z : X → Bracket} {k : X → ℕ} (h : Cost s z) (u : Tally s k) :
    Computes s (fun i => pairFile (z i) (k i)) :=
  (h.blade.rootPlane u).pair ((end_time h.a h.blade h.before (h.x.sub h.p) u).pair
    (end_time h.a h.blade h.after (h.y.sub h.q) u))

variable {n : X → ℕ} {I : ∀ i, SingleCut.Instance (n i)} {j : X → ℕ}

namespace Start
variable (a : Start s I)
include a

theorem bladesCost :
    Cost (Computes.extend s (Serial.labels (fun i => Blade (I i))))
      (fun y => socket (I y.1) y.2) := by
  exact socket_time (s:=Computes.extend s (Serial.labels (fun i => Blade (I i))))
    (n:=fun y => n y.1) (I:=fun y => I y.1) (b:=fun y => y.2)
    (a.lift Sigma.fst (Computes.outer s (Serial.labels (fun i => Blade (I i)))))
    ((Computes.const _ [true]).cat (Computes.inner s (Serial.labels (fun i => Blade (I i)))))

theorem count_all : Tally s (fun i => countAll (I i)) := by
  let l := Serial.labels (fun i => Blade (I i))
  exact Tally.length (encodeMap (c:=l) (fun i => allowanceWord (I i)) (Serial.blades a).words
    (allowance_time a.bladesCost))

theorem extra_time (u : Tally s j) : Tally s (fun i => extra (I i) (j i)) :=
  (u.add ((Tally.const s 4).mul a.count_all)).add (Tally.const s 4)

theorem accuracy_time (u : Tally s j) : Tally s (fun i => accuracy (I i) (j i)) :=
  a.width.shellBits (a.extra_time u)

theorem table_time (u : Tally s j) :
    Computes s (fun i => pack (fun b => pairFile (socket (I i) b) (accuracy (I i) (j i)))
      (Serial.list (Blade (I i)))) := by
  let l := Serial.labels (fun i => Blade (I i))
  exact encodeMap (c:=l) (fun i b => pairFile (socket (I i) b) (accuracy (I i) (j i)))
    (Serial.blades a).words (pair_time a.bladesCost ((a.accuracy_time u).weaken l))
end Start

#print axioms Start.table_time
end PairedInteger.Strip
end
