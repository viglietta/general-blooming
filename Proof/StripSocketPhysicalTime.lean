import StripSocketPhysical

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane meet rear lift err step lift_len)
open SaddleMount.Develop (applyPath Hinge)
open SaddleMount.Strip.Source
open SaddleMount.Strip (parameter Weld path last)
open Socket Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {X : Type} {s : X → Word} {n k j : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {t : ∀ x, DividerTree.Support (groups (I x))} {b : ∀ x, Blade (I x)}
  {a : X → Plane} {x : X → Vec}

namespace Start
variable (h : Start s I)
include h

theorem origin_time (u : Tally s j) : PlaneQ s (fun i => originPlane (I i) (j i)) :=
  h.width.sourceRadius.supportRaw.rootPlane (h.accuracy_time u)

theorem stand_time (u : Tally s j) (f : Tally s (fun i => DividerTree.phase (t i))) :
    PlaneQ s (fun i => stand (I i) (j i) (t i)) :=
  (h.origin_time u).carry (h.walk (t:=t) u f)

theorem offset_time (u : Tally s j) (f : Tally s (fun i => DividerTree.phase (t i))) (v : PlaneQ s a) :
    PlaneQ s (fun i => offsetSide (I i) (j i) (t i) (a i)) :=
  interval_cost (P:=fun i => series (I i) (j i) (Socket.turn (t i)))
    (h.origin_time u) v (h.pins (t:=t) u f) (h.accuracy_time u)
    (phase_info (c:=t) f).1 (fun i => depth_bound (t i))
    (head_time (t:=t) h v f) (fun i => head_le (I i) (t i) (a i))

theorem band_time (u : Tally s j) (f : Tally s (fun i => DividerTree.phase (t i))) (v : PlaneQ s a) :
    PlaneQ s (fun i => band (I i) (j i) (t i) (a i)) :=
  ((h.origin_time u).makeSide (h.offset_time (t:=t) u f v)
    (h.accuracy_time u).stripParameter).carry (h.walk (t:=t) u f)

theorem wall_time (u : Tally s j) (z : Cost s (fun i => socket (I i) (b i)))
    (f : Tally s (fun i => DividerTree.phase (owner (I i) (b i)))) (v : PlaneQ s a) (w : VecQ s x) :
    PlaneQ s (fun i => wall (I i) (j i) (b i) (a i) (x i)) := by
  let t := fun i => owner (I i) (b i)
  have g := h.accuracy_time u
  have l := h.offset_time (t:=t) u f v
  have c := (h.origin_time u).makeSide l g.stripParameter
  exact ((h.origin_time u).attach (z.blade.rootPlane g) c w (l.lateral g.stripParameter) g).carry
    (h.walk (t:=t) u f)

end Start

variable {m : ℕ} (J : SingleCut.Instance m)

def dockFile (j : ℕ) (b : Blade J) (n : Plane) (x : Vec) :=
  let A := stand J j (owner J b)
  let B := plate J j b
  let C := band J j (owner J b) n
  let D := wall J j b n x
  pairWords (planeCode C) (pairWords (planeCode D)
    (pairWords (vcode (meet A B C)) (vcode (rear A B C (-(Socket.width (accuracy J j))^2)))))

def creaseFile (j : ℕ) (b : Blade J) :=
  let z := socket J b
  pairWords (planeCode (stand J j (owner J b))) (pairWords (planeCode (plate J j b))
    (pairWords (dockFile J j b z.before (z.x-z.p)) (dockFile J j b z.after (z.y-z.q))))

def shellFile (j : ℕ) :=
  pairWords (nominal J)
    (pairWords (supportCode (wire J) (FreeNet.Distributed.Twelve.size J) (extra J j))
      (pack (creaseFile J j) (Serial.list (Blade J))))

namespace Start
variable (h : Start s I)
include h

theorem crease_time (u : Tally s j) (z : Cost s (fun i => socket (I i) (b i)))
    (f : Tally s (fun i => DividerTree.phase (owner (I i) (b i)))) :
    Computes s (fun i => creaseFile (I i) (j i) (b i)) := by
  let t := fun i => owner (I i) (b i)
  have p := h.stand_time (t:=t) u f
  have q := (z.blade.rootPlane (h.accuracy_time u)).carry (h.walk (t:=t) u f)
  have d := ((h.accuracy_time u).stripParameter.stripSpan.pow 2).neg
  have r {a : X → Plane} {x : X → Vec} (v : PlaneQ s a) (w : VecQ s x) :
      Computes s (fun i => dockFile (I i) (j i) (b i) (a i) (x i)) :=
    let c := h.band_time (t:=t) u f v
    let l := h.wall_time (b:=b) u z f v w
    c.pair (l.pair ((p.meet q c).pair (p.rear q c d)))
  exact p.pair (q.pair ((r z.before (z.x.sub z.p)).pair (r z.after (z.y.sub z.q))))

theorem sockets_time (u : Tally s j) :
    Computes s (fun i => pack (creaseFile (I i) (j i)) (Serial.list (Blade (I i)))) := by
  let l := Serial.labels (fun i => Blade (I i))
  have w := h.lift Sigma.fst (Computes.outer s l)
  have d := Serial.mountCost (s:=Computes.extend s l)
    (I:=fun y => I y.1) w (fun y => Serial.ordered (I y.1))
    (j:=fun y => y.2) (Computes.inner s l)
  exact encodeMap (c:=l) (fun i => creaseFile (I i) (j i)) (Serial.blades h).words
    (crease_time (s:=Computes.extend s l) (I:=fun y => I y.1) (n:=fun y => n y.1)
      (b:=fun y => y.2) w (u.weaken l) h.bladesCost d)
end Start

theorem body_cost (h : Start s I)
    (d : Computes s (fun i => FreeNet.Source.Wire.wiring (I i))) (u : Tally s j) :
    Computes s (fun i => shellFile (I i) (j i)) :=
  h.file.pair ((from_data (F:=I) d (h.extra_time u)).pair (h.sockets_time u))

theorem body_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (J : SingleCut.Instance m) (j : ℕ),
      u (pairWords (Bridge.NCLWord.encode J) (Bridge.Emit.ones j)) = shellFile J j ∧
      Components J j ∧ ∀ b : Blade J, PairedEnds J j b := by
  obtain ⟨u,h,v⟩ := body_cost (s:=src) (n:=fun i => i.1.1) (I:=fun i => i.1.2) (j:=Prod.snd)
    (Computes.source src).fst data_time (Computes.source src).snd
  exact ⟨u,h,fun {m} J j => ⟨v (⟨m,J⟩,j),components J j,paired_ends J j⟩⟩

#print axioms body_program
end PairedInteger.Strip
end
