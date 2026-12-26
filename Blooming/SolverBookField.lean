import SolverBookFee
import SolverSampleRoll

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {r a t u y z : ℝ} {i j k : ℕ} {p : Profile} {b e : Band} {d : Side}

def Field (d : Side) (r : ℝ) (i j : ℕ) (b : Band) (g : Prop) (P : V) :=
  Charge r b g (d.Y P-center j) (d.base P.z-support r i j (d.Y P))

variable {g : Prop} {P Q : V}

theorem Charge.mono (h : Charge r b g y z) (m : z ≤ t) : Charge r b g y t :=
  ⟨h.1.trans m,fun w => (h.2 w).trans m⟩

theorem Charge.blend {s : ℝ} (h : Charge r b g y z) (k : Charge r b g t u)
    (m : 0 ≤ a) (n : 0 ≤ s) (e : a+s=1) :
    Charge r b g (a*y+s*t) (a*z+s*u) := by
  constructor
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h.1 m)
      (mul_le_mul_of_nonneg_left k.1 n))
    have l := mul_le_mul_of_nonneg_left (b.dist_convex (r^24) y t m n e)
      (pow_nonneg (show 0 ≤ r^2 by positivity) 10)
    unfold fee
    linarith only [l,congrArg (fun w => w*r^44) e]
  intro p
  have q := add_le_add (mul_le_mul_of_nonneg_left (h.2 p) m) (mul_le_mul_of_nonneg_left (k.2 p) n)
  rw [← add_mul,e,one_mul] at q
  exact q

theorem field_convex (d : Side) (r : ℝ) (i j : ℕ) (b : Band) (g : Prop) :
    Convex ℝ {P : SaddleShell.Point | Field d r i j b g (SaddleKin.point P)} := by
  intro P h Q k a c m n e
  let p := SaddleKin.point P
  let q := SaddleKin.point Q
  let v := SaddleKin.point (a • P + c • Q)
  have f : d.Y v = a*d.Y p+c*d.Y q := by
    cases d <;> simp only [v,p,q,Side.Y,SaddleKin.point,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have w : d.base v.z = a*d.base p.z+c*d.base q.z := by
    cases d <;> simp only [v,p,q,Side.base,SaddleKin.point,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change Field d r i j b g p at h
  change Field d r i j b g q at k
  change Field d r i j b g v
  have l : d.Y v-center j=a*(d.Y p-center j)+c*(d.Y q-center j) := by
    linarith only [f,congrArg (fun z => z*center j) e]
  have z : support r i j (d.Y v) = a*support r i j (d.Y p)+c*support r i j (d.Y q) := by
    rw [f]
    unfold support
    linarith only [congrArg (fun z => z*(r^20*(center j^2-center i^2)-Attach.tangent r j*center j)) e]
  rw [Field,l,w,z,show a*d.base p.z+c*d.base q.z-
      (a*support r i j (d.Y p)+c*support r i j (d.Y q)) =
      a*(d.base p.z-support r i j (d.Y p))+c*(d.base q.z-support r i j (d.Y q)) by ring]
  exact Charge.blend h k m n e

theorem sample (s : Pair.Small r) (f : Fits p) (v : Bool) (w : bounded b)
    (matchAt : j = k → if g then p = Profile.wide z ∧ b = full else p = Profile.band b e)
    (lo : r^2 ≤ z) :
    Field d r i k b g (point d r i j a p (atEnd p v)) := by
  by_cases h : j = k
  · subst j
    rw [Field,along,excess,longitudinal,add_sub_cancel_left]
    exact profile_fee s v g (matchAt rfl) lo
  apply Charge.mono _ (signed_surplus d s f v h)
  rw [along]
  exact distant s f v h w g

theorem blade {m : ℕ} {C : FanSample.Chart m} (p : C.contains P)
    (a : Field d r i j b g C.apex) (u : Field d r i j b g C.pivot)
    (f : ∀ x, Field d r i j b g (C.sample x)) :
    Field d r i j b g P :=
  FanSample.Chart.convex_mem p (field_convex d r i j b g) a u f

#print axioms field_convex
#print axioms sample
end TriangleTree.Book.Clear
