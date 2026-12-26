import SolverSampleShellBase
import SolverSampleShellProfile

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

abbrev Slot (ι : Type*) := Option (Bool × ι)

def Part (L : ι → Side) (B : Option ι) (μ : ℝ) (P : Point) : Slot ι → Prop
  | none => Panel.Material L B P none
  | some (b,i) => RimAt L i P ∧ μ^10*μ/3 < (wall b (L i)).shift ∧
      ∀ j, B = some j → i ≠ j ∧ b = false ∧ (L i).shift ≤ (L j).shift

def compatible (L : ι → Side) (μ : ℝ) (j : ι) (b : Bool) : Slot ι → Prop
  | none => True
  | some (a,i) => i ≠ j ∧ (Nonempty (Corner L μ i j) → a = b)

def trace (L : ι → Side) (t : ℝ) (P : Point) : Slot ι → ℝ → Point
  | none => fun _ => placed t P
  | some (b,i) => fun τ => swing b (L i) t τ P

def weight (P : Point) : Slot ι → ℝ
  | none => 0
  | some (b,_) => (cross b 1 P).2.2

variable {m n : Slot ι} {B : Option ι}

theorem Part.cell (p : Part L B μ P m) : P ∈ SaddleShell.cell L := by
  rcases m with _|⟨b,i⟩
  · rcases p with ⟨h,_⟩|⟨_,_,h⟩
    · exact h
    exact h.1
  exact p.1.1

theorem Part.nonneg (p : Part L B μ P m) : 0 ≤ weight P m := by
  rcases m with _|⟨b,i⟩
  · exact le_rfl
  exact (cross_cell b p.cell).1.1

theorem Part.pos (h : 0 < μ) (p : Part L B μ P (some (b,i))) :
    0 < (wall b (L i)).shift :=
  (show 0 < μ^10*μ/3 by positivity).trans p.2.1

theorem weight_zero (m : Slot ι) (z : weight P m = 0) (L : ι → Side) (t τ : ℝ) :
    trace L t P m τ = placed t P := by
  rcases m with _|⟨b,i⟩
  · rfl
  exact swing_fixed (b:=b) z _ _ _

theorem Part.start (h : 0 < μ) (p : Part L B μ P m) (t : ℝ) :
    trace L t P m 1 = placed t P := by
  rcases m with _|⟨b,i⟩
  · rfl
  exact swing_start (p.pos h) t P

theorem Part.rigid (p : Part L B μ P m) (q : Part L B μ Q m)
    (v : τ ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    sqDist (trace L t P m τ) (trace L t Q m τ) = sqDist (placed t P) (placed t Q) := by
  rcases m with _|⟨b,i⟩
  · rfl
  exact swing_rigid b p.1 q.1 t v

theorem trace_cont (L : ι → Side) (t : ℝ) (m : Slot ι) :
    Continuous (fun z : Point × ℝ => trace L t z.1 m z.2) := by
  rcases m with _|⟨b,i⟩
  · simp only [trace,placed]
    fun_prop
  cases b <;> simp only [trace,swing,cross,pose,push,gain,Bool.false_eq_true,
    ite_true,ite_false] <;> fun_prop

theorem weight_cont (m : Slot ι) : Continuous (fun P => weight P m) := by
  rcases m with _|⟨b,i⟩
  · exact continuous_const
  exact (cross_cont b 1).snd.snd

#print axioms Part.start
#print axioms Part.rigid
#print axioms trace_cont
#print axioms weight_zero
end TriangleTree.Book.Jacket
