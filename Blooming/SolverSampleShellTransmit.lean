import SolverSampleShellOffset
import SolverSampleShellBound

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {U V : Side} {s : ℝ}

def sign (rear : Bool) : ℝ := if rear then -1 else 1

@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem shifted (e : I.shift = sign b * s) : (wall b I).shift = s := by
  cases b <;> simp [wall,e,sign]

def radius (H I : Side) := -cosine H I

theorem radius_bounds (H I : Side) : radius H I ∈ Set.Icc (-1:ℝ) 1 := by
  refine ⟨neg_le_neg (cosine_le H I),?_⟩
  unfold radius cosine
  nlinarith [I.unit,H.unit,sq_nonneg (I.a+H.a),sq_nonneg (I.b+H.b)]

def reach (H I : Side) (D s : ℝ) := (s-D*radius H I)/|H.det I|

def out (H I : Side) (D a : ℝ) := D*radius H I + a*|H.det I|

def transmitted (μ φ : ℝ) (H I U V : Side) :=
  out U V (offset μ φ) (reach H I (offset μ φ) (μ^10))

theorem transmit (h : Aperture μ φ) (p : μ ≤ |H.det I|) (q : μ ≤ |U.det V|) :
    let D := offset μ φ
    let s := μ^10
    let a := reach H I D s
    out H I D a = s ∧ s/2 < a ∧ a < 2*s/μ ∧
      s*μ/3 < transmitted μ φ H I U V ∧ transmitted μ φ H I U V < 3*s/μ := by
  have w := pow_pos h.small.1 10

  exact endpoint_shift h.small w h.range h.range
    ⟨mul_le_of_le_one_left w.le (sub_le_self _ (by positivity)),le_rfl⟩
    ⟨p,H.det_bound I⟩ ⟨q,U.det_bound V⟩ (radius_bounds H I) (radius_bounds U V) rfl

def Travel (H I : Side) (b : Bool) (D a : ℝ) :=
  H.shift = -sign b * D ∧ I.shift = sign b * out H I D a

theorem transfer (h : Aperture μ φ) (p : μ ≤ |H.det I|) (q : μ ≤ |U.det V|)
    (d : H.shift = -sign b * offset μ φ) (u : U.shift = -sign b * offset μ φ)
    (s : I.shift = sign b * μ^10) (v : V.shift = sign b * transmitted μ φ H I U V) :
    ∃ a > 0, Travel H I b (offset μ φ) a ∧ Travel U V b (offset μ φ) a := by
  let w := transmit h p q
  exact ⟨_,(half_pos (pow_pos h.small.1 10)).trans w.2.1,
    ⟨d,by rw [w.1]; exact s⟩,u,v⟩

def displacement (H I : Side) :=
  H.a * H.dy I - H.b * H.dx I

theorem Travel.leg (h : Travel H I b D s) (z : H.det I ≠ 0) :
    displacement H I * H.det I = sign b * s * |H.det I| := by
  have g := Side.solve z
  have c := h.1
  have f := h.2
  unfold out radius cosine at f
  unfold displacement
  conv_lhs => unfold Side.det
  linear_combination g.2 + f - (H.a*I.a+H.b*I.b) * (g.1 + c) +
    (I.a * H.dx I + I.b * H.dy I) * H.unit

#print axioms transfer
#print axioms Travel.leg
end TriangleTree.Book.Jacket
