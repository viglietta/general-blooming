import StripSocketRatio

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

structure Weld (a b c d : Plane) : Prop where
  parent : dot a.1 a.1 = 1
  child : dot b.1 b.1 = 1
  incoming : dot c.1 c.1 = 1
  outgoing : dot d.1 d.1 = 1
  first : det a b c ≠ 0
  second : det a b d ≠ 0
  third : det a c d ≠ 0
  fourth : det b c d ≠ 0
  front : meet a b d = meet a b c
  seam : ∀ s : ℚ, rear a b d s = rear a b c s
  interior : ∀ x : R, (residual c x ≤ 0 ∧ residual d x ≤ 0) ↔
    (residual b x ≤ residual a x ∧ residual c x ≤ 0) ∨
    (residual a x ≤ residual b x ∧ residual d x ≤ 0)

end SaddleMount.Strip

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value fresh fresh_unit parameter parameter_large Weld)
open SaddleMount.Strip.Terminal (direction fraction attach connection slope_read fresh_read localInterior)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane)
set_option maxHeartbeats 220000

variable {m k j : ℕ} {a b n c : Plane} {p x : Vec}

def entering (a n : Plane) (k : ℕ) := fresh (parameter k) (rootPlane a k) (tangentPlane (rootPlane a k) n k)
def leaving (a b n : Plane) (x : Vec) (k : ℕ) :=
  attach (rootPlane a k) (rootPlane b k) (entering a n k) x (beta k) k

theorem fresh_det (v : det a b n ≠ 0) (k : ℕ) :
    det a b (fresh (parameter k) a n) ≠ 0 ∧
    meet a b (fresh (parameter k) a n) = meet a b n := by
  have f := fresh_read (a:=a) (n:=n) (show 2 ≤ parameter k by linarith only [parameter_large k])
  let u := alpha k
  let t := beta k
  have e : det a b (fresh (parameter k) a n) = t * det a b n := by
    change det a b (u • a + t • n) = _
    simp [det,cross,dot];ring
  have w := e.trans_ne (mul_ne_zero f.2.1.ne' v)
  refine ⟨w,?_⟩
  obtain ⟨g,h,o⟩ := SaddleMount.EffectivePlane.incidence v
  apply meet_eq w g h
  change dot (meet a b n) (u • a.1 + t • n.1) = u*a.2 + t*n.2
  rw [dot_comm,dot_add,dot_scale,dot_scale,dot_comm a.1,dot_comm n.1,g,o]

def Aim (a b n d : Plane) (x : Vec) (k : ℕ) : Prop :=
  ∃ y r : ℚ, 0 < y ∧ 0 < alpha k + beta k * r ∧ r ≤ fraction a b n x ∧
    fraction a b n x - r ≤ 1/2^k ∧
    d = y • (alpha k • b + beta k • (n - r • (a-b)))

theorem attach_weld (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1)
    (hc : dot c.1 c.1 = 1) (f : det a b c ≠ 0)
    (e : c = alpha k • a + beta k • n)
    (away : dot (direction b x) a.1 ≠ 0) (u : |fraction a b n x| ≤ 2^(3*m+2))
    (g : 4*m+3 ≤ k) :
    let d := attach a b c x (beta k) k
    Weld a b c d ∧ Aim a b n d x k := by
  have p := tilt_margin g u
  have t : 0 < beta k := (fresh_read (a:=a) (n:=n)
    (show 2 ≤ parameter k by linarith only [parameter_large k])).2.1
  have q : 0 < fraction a b c x := by rw [e,slope_read away];exact p
  obtain ⟨j,v,w,y,h,l,z⟩ := connection hc f t e away p k
  exact ⟨⟨ha,hb,hc,j,f,v,w,y,h,l,fun x => localInterior hc f q _ x⟩,z⟩

theorem Target.weld (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : j+4*m+3 ≤ k) :
    let A := rootPlane a k
    let B := rootPlane b k
    let N := tangentPlane A n k
    let C := entering a n k
    let D := leaving a b n x k
    Weld A B C D ∧ Aim A B N D x k ∧
    err (lift (meet A B C)) (lift p) ≤ step j^2 := by
  intro A B N C D
  obtain ⟨f,u,t,w,y,z⟩ := v.solve h g
  obtain ⟨q,r⟩ := v.ratio h (by omega : 2*m+1 ≤ k) u f (c:=N) t.unit
  obtain ⟨e,o⟩ := fresh_det y k
  have c : dot C.1 C.1 = 1 := fresh_unit _ f.unit t.unit w
  have a₁ := attach_weld (a:=A) (b:=B) (c:=C) (k:=k) f.unit u.unit c e rfl q r (by omega)
  exact ⟨a₁.1,a₁.2,by rw [show meet A B C = meet A B N from o]; exact z⟩

#print axioms Target.weld
end PairedInteger.Strip.Socket
end
