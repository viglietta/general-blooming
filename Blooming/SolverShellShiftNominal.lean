import SolverShellShiftLift
import SolverShellShiftSize
import SolverShellShiftPrecision
import SolverShellShiftEmit

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale
open BitGrid SaddleKin SaddleMount.DividerPose.Stability
open SaddleShell (sqDist)
open SaddleShell.DividerMotion
open Complexity
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

namespace Rational
variable {b : ℕ}

theorem height_box {x : ℝ} (h : Height b x) : |x| ≤ 2^b := by
  obtain ⟨p,q,hq,hp,_,e⟩ := h.positive
  have v : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have t := le_mul_of_one_le_left (abs_nonneg x) v
  rw [← abs_of_nonneg (zero_le_one.trans v),← abs_mul,e] at t
  exact t.trans (by exact_mod_cast hp)

theorem room_fit {a : ℕ} (h : metric_bits b ≤ a) :
    5*(2:ℝ)^(25000*budget b) ≤ 2^envelope b a := by
  calc
    _ ≤ (2:ℝ)^3 * 2^(25000*budget b) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2:ℝ)^(3+25000*budget b) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold metric_bits at h
      unfold envelope
      omega

variable {a n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}

theorem fit_all (s : Sampled (Z.board S)) (h : metric_bits (bound I) ≤ a) (q : Blade I → ℝ) :
    ShellScale.Fits Z S (2^envelope (bound I) a) q := by
  have v (i : Tile I) (j : (Z.sheet S 0 i).outline.Vertex) :
      Within (2^(25000*budget (bound I))) (point (Z.spatial S 0 i j.val)) := by
    have e := spatial_zero s 0 i j
    exact ⟨height_box e.1,height_box e.2.1,height_box e.2.2⟩
  intro i x hx
  exact (vertices_fit (Z:=Z) (S:=S) v q i x hx).mono (room_fit h)

def ApartAt (R : Z.Route S (Scheme.bent I)) (a : ℕ) :=
  ∀ q ∈ R.K, ∀ i j, i ≠ j → ¬ Z.link i j → ¬ Z.link j i →
    ∀ x ∈ Z.zone S i, ∀ y ∈ Z.zone S j,
      (tiny a)^2 ≤ sqDist (Z.spatial S q i x) (Z.spatial S q j y)

theorem nominal (s : Sampled (Z.board S)) {R : Z.Route S (Scheme.bent I)}
    (g : ApartAt R a) : Nominal R (metric_bits (bound I)+a) := by
  have h : metric_bits (bound I) ≤ metric_bits (bound I)+a := Nat.le_add_right _ _
  refine ⟨fun i => ShiftChain.margin_smaller (A:=Z.planar S i) (margins s i) (tiny_pos _) (tiny_anti h),
    fun q _ => fit_all s h q,?_⟩
  intro q hq
  refine ⟨tiny_pos _,?_,?_⟩
  · intro i j ne u v x hx y hy
    rw [Z.at_rest,Z.at_rest]
    exact (pow_le_pow_left₀ (tiny_pos _).le (tiny_anti (Nat.le_add_left _ _)) _).trans
      (g q hq i j ne u v x hx y hy)
  · intro i ne x hx
    rw [Z.at_rest]
    exact (Z.off_dock S q ne hx).trans (neg_le_neg (tiny_le_one _))

end Rational

namespace Code
open Real

def size (w : Word) := cap w.length
def extra (a : Word → ℕ) (w : Word) := Rational.metric_bits (size w) + a w
def key (a : Word → ℕ) (w : Word) := precision (size w) (extra a w)

theorem size_cost : Unary size := by
  unfold size cap
  exact ((Unary.const 20).mul (Unary.length.add (Unary.const 40))).add (Unary.const 65)

theorem bits_cost : Unary (fun w => bits (size w)) := by
  unfold bits
  exact (Unary.const 100).mul (Unary.bound_plus_one.mul Unary.bound_plus_one)

theorem budget_cost : Unary (fun w => Rational.budget (size w)) :=
  ((bits_cost.add size_cost).add (Unary.const 1000)).mul Unary.bound_plus_one

theorem extra_cost {a : Word → ℕ} (h : Unary a) : Unary (extra a) := by
  have v := ((Unary.const 12).mul ((Unary.const 25000).mul budget_cost)).add (Unary.const 8)
  exact (((Unary.const 10).mul v).add (Unary.const 7)).add h

theorem key_cost {a : Word → ℕ} (h : Unary a) : Unary (key a) := by
  have p := extra_cost h
  have u := (((Unary.const 45).mul bits_cost).add (Unary.const 1)).add p
  exact ((((Unary.const 10).mul size_cost).add u).add (Unary.const 1)).add (p.add (Unary.const 3))

theorem full_cost {a : Word → ℕ} (h : Unary a) :
    PolyTime (fun w => packet (key a) (Source.Wire.writer w)) := send (key_cost h)

variable {a : Word → ℕ} {n : ℕ} {I : SingleCut.Instance n} {Z : Scheme I}
    {S : Scale I (front (bound I)) (lever (bound I))}

theorem full_packet (s : Rational.Sampled (Z.board S)) {R : Z.Route S (Scheme.bent I)}
    (g : Rational.ApartAt R (a (Source.Wire.wiring I))) :
    let w := Source.Wire.writer (Bridge.NCLWord.encode I)
    let k := key a w
    ∃ B : Model I, B.Z = Z ∧ B.r = (frontLiteral w).eval ∧ B.D = (leverLiteral w).eval ∧
      cos B.σ = (cosine k).eval ∧ sin B.σ = (sine k).eval ∧
      B.μ = (thickness k (cap w.length + 1)).eval ∧ B.Faithful ∧
      ∀ rule, B.staticInput.data.Blooms rule ↔ I.canReverse := by
  dsimp only
  rw [Source.Wire.writer_spec,front_exact,lever_exact]
  obtain ⟨B,z,x,y,b,m,_,q,t⟩ := precise_model (Rational.nominal s g)
  refine ⟨B,z,x,y,?_,?_,?_,q,t⟩
  · exact (congrArg cos b).trans (cosine_exact _).symm
  · exact (congrArg sin b).trans (sine_exact _).symm
  · exact m.trans (thickness_exact _ _).symm

#print axioms full_cost
#print axioms full_packet
end Code
end FreeNet.Distributed.Twelve.ShellScale
