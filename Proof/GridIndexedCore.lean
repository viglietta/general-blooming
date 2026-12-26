import IntegerTriangleRear
import QuantWingTime

namespace SaddleMount.TrianglePair.Wing
open EffectivePlane ExplicitNormal Approx Approx.Quant Approx.Grid TriangleTree.Deform
set_option maxHeartbeats 650000

structure Hub (α : Type) where
  a : α
  b : α
  x : α
  w : α
  c : α
  d : α
  y : α
  z : α

namespace Hub
variable {α : Type} {e B p k K : ℕ} {f : α → R} {g : α → V} {h : Hub α}

structure Proper (h : Hub α) : Prop where
  lower : Four.distinct (h.c,h.a,h.b,h.x)
  upper : Four.distinct (h.d,h.a,h.b,h.c)
  west : Four.distinct (h.y,h.c,h.d,h.x)
  east : Four.distinct (h.z,h.c,h.d,h.w)

def rear (h : Hub α) (g : α → V) (K : ℕ) (n : V) :
    Caps (g h.a) (g h.b) (g h.x) (g h.w) :=
  let u := headPlanes (g h.a) (g h.b) (g h.x) (g h.x) (g h.c) K (g h.a) (g h.b) n (g h.x)
  let v := headPlanes (g h.a) (g h.b) (g h.c) (g h.c) (g h.d) K (g h.a) (g h.b) n u.point
  let west := headPlanes (g h.c) (g h.d) (g h.x) (g h.x) (g h.y) K u.point v.point v.right.1 (g h.x)
  let east := headPlanes (g h.c) (g h.d) (g h.w) (g h.w) (g h.z) K u.point v.point v.right.1 (g h.w)
  ⟨u.point,v.point,west.point,east.point,u.base.1,v.base.1,
    west.right.1,east.right.1,west.base.1,east.base.1⟩

def more (B p k : ℕ) := need k (marginBits B p) (B+3)
def bits (B p k : ℕ) := more B p (more B p (more B p k))

theorem more_le (B p k : ℕ) : k ≤ more B p k := by unfold more need edgeBits; omega

structure Built (h : Hub α) (g : α → V) (k : ℕ)
    (t : Caps (g h.a) (g h.b) (g h.x) (g h.w)) : Prop where
  valid : t.Valid
  lower : err (lift t.c) (lift (g h.c)) ≤ EffectivePlane.step k ^ 2
  upper : err (lift t.d) (lift (g h.d)) ≤ EffectivePlane.step k ^ 2
  west : err (lift t.y) (lift (g h.y)) ≤ EffectivePlane.step k ^ 2
  east : err (lift t.z) (lift (g h.z)) ≤ EffectivePlane.step k ^ 2

theorem build (r : Robust e B p f g) (v : h.Proper) {n : V}
    (s : Seed (g h.a) (g h.b) n) (m : bits B p k ≤ K) :
    h.Built g k (h.rear g K n) := by
  let l := more B p k
  let j := more B p l
  have a : k ≤ l := more_le _ _ _
  have b : l ≤ j := more_le _ _ _
  have c : j ≤ K := (more_le _ _ _).trans m
  have high : requestBits j (marginBits B p) (B+3) ≤ K := by
    apply le_trans _ m
    change requestBits j _ _ ≤ more B p j
    unfold requestBits more need edgeBits
    omega
  have mid : requestBits l (marginBits B p) (B+3) ≤ K := by unfold requestBits at *; omega
  have low : requestBits k (marginBits B p) (B+3) ≤ K := by unfold requestBits at *; omega
  have exact0 (x : α) (i : ℕ) : err (lift (g x)) (lift (g x)) ≤ EffectivePlane.step i ^ 2 := by
    simp [err,len,inner]; positivity
  obtain ⟨_,u,z,_,_⟩ := head_close (k:=j) r v.lower v.lower s (exact0 _ _) (exact0 _ _) (exact0 _ _) high
  obtain ⟨_,d,t,_,link⟩ := head_close (k:=l) r v.upper v.upper s (exact0 _ _) (exact0 _ _) u mid
  have q := u.trans (step2_down b)
  obtain ⟨_,y,first,_,xy⟩ := head_close (k:=k) r v.west v.west link q d (exact0 _ _) low
  obtain ⟨_,w,second,_,wz⟩ := head_close (k:=k) r v.east v.east link q d (exact0 _ _) low
  exact ⟨⟨z.2,t.last,first,second,xy,wz⟩,q.trans (step2_down a),d.trans (step2_down a),y,w⟩

#print axioms build
end Hub
end SaddleMount.TrianglePair.Wing
