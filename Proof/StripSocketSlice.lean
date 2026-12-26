import StripSocketHead

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value value_smul)
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512

open SaddleMount.Strip.Source (crease explicit_scale)
open SaddleMount.Strip.Source (correction_small)
open SaddleMount.Strip (parameter)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (tangentPlane makeSide)

open SaddleMount.Strip.Source (normalBits rootPlane)
open SaddleMount.TrianglePair.Approx.Quant (component quantize)
open SaddleMount.Strip.Source (recordOffset)
open SaddleMount.ExplicitNormal (dot_scale dot_comm)

theorem component_mul {r : ℚ} (h : 0 < r) (x L : ℚ) (k : ℕ) :
    component (r * x) (r^2 * L) k = component x L k := by
  rw [component,component,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 h.ne')]
  simp only [show r*x < 0 ↔ x < 0 from by simpa using (mul_lt_mul_iff_right₀ h : r*x < r*0 ↔ x < 0)]

theorem tangent_mul {r : ℚ} (h : 0 < r) (a n : Plane) (k : ℕ) :
    tangentPlane a (r • n) k = tangentPlane a n k := by
  have e : dot (r • n).1 (r • n).1 = r^2 * dot n.1 n.1 := by
    rw [Prod.smul_fst,dot_scale,dot_comm,dot_scale];ring
  have p (m : ℕ) : quantize (r • n).1 m = quantize n.1 m := by
    simp only [quantize,e]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,component_mul h]
  simp only [tangentPlane,p]
  rw [recordOffset,recordOffset,e,mul_assoc,Prod.smul_snd,
    smul_eq_mul,component_mul h]

variable {m k i u j l : ℕ} {A a b n : Plane} {pin : Fin m → Plane} {p x : Vec}

def intervalSide (A : Plane) (pin : Fin m → Plane) (k u i : ℕ) (n : Plane) :=
  tangentPlane A n k + shift pin k u i

theorem interval_mul {r : ℚ} (h : 0 < r) :
    intervalSide A pin k u i (r • n) = intervalSide A pin k u i n := by
  rw [intervalSide,intervalSide,tangent_mul h]

theorem Arm.interval_bound (v : Arm m k (rootPlane a k) pin) (hu : u ≤ i) (hi : i ≤ m)
    (f : Target a b n p x) (g : budget a b n p x ≤ l) (h : j+4*l+5 ≤ k) :
    let A := rootPlane a k
    let B := rootPlane b k
    let N := intervalSide A pin k u i n
    Adjusted k n N ∧ dot N.1 A.1 = 0 ∧ Attached A B N p x k j := by
  obtain ⟨y,w,d,q,_,_⟩ := f.solve g (show j+4*l+3 ≤ k by omega)
  have r := add_control d (v.interval hu hi)
  have z := v.interval_side q u i
  exact ⟨r,z,adjusted_attachment f g h y w r z⟩

variable {X : Type} {s : X → Word} {M K W U : X → ℕ} {P : ∀ x, Fin (M x) → Plane}
  {B G : X → Plane}

theorem interval_cost (f : PlaneQ s B) (nq : PlaneQ s G)
    (h : Computes s (fun x => pinTable (P x) (fun _ => crease (K x))))
    (w : Tally s K) (z : Tally s W) (d : ∀ x, W x ≤ M x)
    (v : Tally s U) (e : ∀ x, U x ≤ W x) :
    PlaneQ s (fun x => intervalSide (B x) (P x) (K x) (U x) (W x) (G x)) := by
  have r := (Q.const s 2).div w.stripParameter
  have dn := (drift_cost (p:=P) (u:=fun x _ => crease (K x)) h z d).coeff r
  have dp := (drift_cost (p:=P) (u:=fun x _ => crease (K x)) h v
    (fun x => (e x).trans (d x))).coeff r
  exact (f.tangentPlane nq w).plus (PlaneQ.mk (dn.normal.sub dp.normal) (dn.height.sub dp.height))

#print axioms Arm.interval_bound
#print axioms interval_cost
end PairedInteger.Strip.Socket
end
