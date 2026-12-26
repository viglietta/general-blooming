import SolverScaleAxes
import SolverPolyInputs

namespace FiniteDrawing.FiniteZero.Thom
open Complexity Bridge.Workspace Finset

variable {X : Type} {s : X → Word} {p : X → Poly} {e : X → ℕ}

theorem PolyAccess.neg (hp : PolyAccess s p) : PolyAccess s (fun x => -p x) := by
  obtain ⟨a,ha,eq⟩ := hp
  refine ⟨fun x i => -a x i,?_,fun x i => by simp [eq]⟩
  intro Y u x i hx hi
  exact (ha x hx hi).neg

theorem PolyAccess.pow (hp : PolyAccess s p) (he : Short s e) :
    PolyAccess s (fun x => p x ^ e x) := by
  have family : PolyFamily s (fun x _ => p x) := by
    intro Y u x i hx _
    exact hp.lift x hx
  simpa only [prod_const,card_range] using PolyFamily.prod (F:=fun x _ => p x) family he

end FiniteDrawing.FiniteZero.Thom

namespace Bridge.Workspace.ScaleAxes
open Complexity FiniteDrawing.FiniteZero.Thom Finset

variable {X : Type} {s : X → Word}
    {D d b M E : X → ℕ} {c : X → ℕ → Poly} {R A : X → Poly}

theorem bound_space (hD : Short s D) (hM : Short s M) (hE : Short s E) :
    Short s (fun x => bound (D x) (M x) (E x)) :=
  (hM.add hE).add (hD.mul (hM.add hE))

theorem scaled_space (hd : Short s d) (hc : PolyFamily s c)
    (hr : PolyAccess s R) (ha : PolyAccess s A) (hb : Short s b) :
    PolyAccess s (fun x => scaled (d x) (c x) (R x) (A x) (b x)) :=
  ((hc id (Space.id s) hb).neg.mul hr).mul (ha.pow ((hd.sub hb).sub (Short.const s 1)))

theorem row_space (hD : Short s D) (hd : Short s d) (hc : PolyFamily s c)
    (hr : PolyAccess s R) (ha : PolyAccess s A) :
    Walk.Entries s (fun x => row (D x) (d x) (c x) (R x) (A x)) := by
  intro Y u x b j ctx hb hj
  have family : PolyFamily u (fun y => c (x y)) := by
    intro Z v y i hy hi
    exact hc (x ∘ y) (ctx.lift y hy) hi
  have off := (hD.succ.sub hd).lift x ctx
  have g := scaled_space (c:=fun y => c (x y)) (hd.lift x ctx) family (hr.lift x ctx) (ha.lift x ctx) (hb.sub off)
  apply (ExactInt.cond (off.le_bit hb) (g.intCoeff hj) (ExactInt.const u 0)).change
  intro y
  simp [row]

theorem equation (hD : Short s D) (hd : Short s d) (hM : Short s M) (hE : Short s E)
    (hc : PolyFamily s c) (hr : PolyAccess s R) (ha : PolyAccess s A)
    (le : ∀ z, d z ≤ D z + 1) (eq : ∀ z, A z = R z * c z (d z))
    (dc : ∀ z b, b ≤ d z → natDegree (c z b) ≤ M z)
    (dr : ∀ z, natDegree (R z) ≤ E z) :
    Short s (fun z => bound (D z) (M z) (E z)) ∧
    Walk.Entries s (fun z => row (D z) (d z) (c z) (R z) (A z)) ∧
    ∀ (z : X) (t x : ℝ), (∑ b ∈ range (d z+1), (c z b).eval t * x ^ b) = 0 →
      ((A z).eval t * x) ^ (D z+1) =
        ∑ b ∈ range (D z+1), ∑ j ∈ range (bound (D z) (M z) (E z) + 1),
          (row (D z) (d z) (c z) (R z) (A z) b j : ℝ) * t ^ j *
            ((A z).eval t * x) ^ b := by
  refine ⟨bound_space hD hM hE,row_space hD hd hc hr ha,?_⟩
  intro z t x root
  exact expanded (le z) (eq z) (dc z) (dr z)
    (fun b _ => (scaled_space hd hc hr ha (Short.const s b)).integral z) root

theorem input {v : X → ℕ → ℕ → ℤ} (hM : Short s M) (hv : Walk.Entries s v) :
    PolyFamily s (fun z b => fromCoeffs (M z) (v z b)) := by
  intro Y u x b ctx hb
  apply PolyAccess.ofCoeffs (hM.lift x ctx)
  intro Z w y j hy hj
  exact hv (x ∘ y) (ctx.lift y hy) (hb.lift y hy) hj

#print axioms equation
#print axioms input
end Bridge.Workspace.ScaleAxes
