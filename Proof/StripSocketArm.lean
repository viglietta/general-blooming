import StripAdjustedAttach

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane
open SaddleMount.Strip (value Weld parameter path last fresh)
open SaddleMount.Strip.Source
set_option maxHeartbeats 270000

structure Arm (m k : ℕ) (A : Plane) (pin : Fin m → Plane) : Prop where
  base : dot A.1 A.1 = 1
  unit : ∀ i, dot (pin i).1 (pin i).1 = 1
  surface : ∀ i, dot (pin i).1 A.1 = 0
  bound : ∀ i, |(pin i).2| ≤ (2:ℚ)^(k+4)
  length : (m:ℚ) ≤ 2^k
  bits : 3 ≤ k

variable {m j l i k : ℕ} {A a b n : Plane} {pin : Fin m → Plane} {p x : Vec}

def route (A : Plane) (pin : Fin m → Plane) (k i : ℕ) (h : i ≤ m) :=
  hinges A pin (fun _ => crease k) i h

def correctionAt (pin : Fin m → Plane) (k i : ℕ) :=
  (2/parameter k) • driftSum pin (fun _ => crease k) i

def sideAt (A : Plane) (pin : Fin m → Plane) (k i : ℕ) (n : Plane) :=
  tangentPlane A n k + correctionAt pin k i

def spine (A : Plane) (pin : Fin m → Plane) (k i : ℕ) :=
  supports A pin (fun _ => crease k) i

theorem Arm.small (v : Arm m k A pin) (hi : i ≤ m) : SmallCorrection k (correctionAt pin k i) :=
  correction_small v.unit (fun _ => crease_square k) v.bound hi v.bits
    ((show (i:ℚ) ≤ m by exact_mod_cast hi).trans v.length)

theorem Arm.plane (v : Arm m k A pin) (hi : i ≤ m) :
    carryPlanes (route A pin k i hi) A = last (spine A pin k i) A :=
  (carry_supports v.base v.unit v.surface (fun _ => crease_square k) hi).1

theorem Arm.correct (v : Arm m k A pin) (hi : i ≤ m)
    (hn : dot n.1 n.1 = 1) (hp : dot n.1 A.1 = 0) :
    let l := route A pin k i hi
    path (spine A pin k i) A (fresh (parameter k) A n) =
      carryPlanes l (makeSide (parameter k) A (n + correctionAt pin k i)) :=
  transmitted_side v.base v.unit v.surface (fun _ => crease_square k) hn hp
    (by unfold parameter; positivity) hi

def Built (pin : Fin m → Plane) (k i j : ℕ) (hi : i ≤ m) (a b n : Plane) (p x : Vec) : Prop :=
  let U := rootPlane a k
  let B := rootPlane b k
  let N := sideAt U pin k i n
  let l := route U pin k i hi
  let L := spine U pin k i
  Attached U B N p x k j ∧
    path L U (entering a n k) = carryPlanes l (makeSide (parameter k) U N)

theorem Arm.build (v : Arm m k (rootPlane a k) pin) (hi : i ≤ m)
    (f : Target a b n p x) (g : budget a b n p x ≤ l) (h : j+4*l+5 ≤ k) :
    Built pin k i j hi a b n p x := by
  have t := f.solve g (show j+4*l+3 ≤ k by omega)
  obtain ⟨u,w,d,q,_,_⟩ := t
  have r := add_control d (v.small hi)
  have z := effective_perp q (drift_perp v.surface (fun _ => crease k) i) (parameter k)
  exact ⟨adjusted_attachment f g h u w r z,v.correct hi d.unit q⟩

#print axioms Arm.build
end PairedInteger.Strip.Socket
end
