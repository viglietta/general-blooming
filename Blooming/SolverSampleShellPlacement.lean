import SolverSampleShellWorld
import SolverSampleShellTurn
import SolverSampleShellSlot

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {B : Option ι} {E : Placement} {m : Slot ι}

theorem sq_mix (P Q Z : Point) (x : ℝ) :
    sqDist Z (mix3 P Q x) =
      (1-x)*sqDist Z P + x*sqDist Z Q - x*(1-x)*sqDist P Q := by
  simp only [sqDist,mix3]
  ring

theorem sq_zero {P Q : Point} (z : sqDist P Q = 0) : P = Q := by
  have s := sq_lower P Q
  rw [z] at s
  exact dist_eq_zero.mp (by nlinarith)

theorem affine_of_rigid {f : Point → Point} (l : ∀ X Y, sqDist (f X) (f Y) = sqDist X Y)
    (X Y : Point) (x : ℝ) : f (mix3 X Y x) = mix3 (f X) (f Y) x := by
  apply sq_zero
  rw [sq_mix,l,l,l,← sq_mix]
  simp [sqDist]

def applyAt (E : Placement) (L : ι → Side) (t : ℝ) : Slot ι → ℝ → Point → Point
  | none => fun _ X => X
  | some (b,i) => fun u X => E.f (cross b t
      (rotate (wall b (L i)) t (1-u) (cross b t (E.readout X))))

theorem applyAt_rigid (E : Placement) (L : ι → Side) (t : ℝ) (m : Slot ι) (u : ℝ)
    (X Y : Point) : sqDist (applyAt E L t m u X) (applyAt E L t m u Y) = sqDist X Y := by
  rcases m with _|⟨b,i⟩
  · rfl
  simp only [applyAt,E.rigid,cross_dist,rotate_rigid,E.readout_rigid]

def motion (E : Placement) (L : ι → Side) (t : ℝ) (m : Slot ι) (u : ℝ) : Placement where
  f := applyAt E L t m u

  rigid := applyAt_rigid E L t m u
  affine := affine_of_rigid (applyAt_rigid E L t m u)
  cont := by
    rcases m with _|⟨b,i⟩
    · exact continuous_id
    have h : Continuous E.readout := E.coordinates.continuous
    have x := cross_cont b t
    have y := E.cont
    simp only [applyAt,rotate,turn]
    fun_prop

theorem Part.rotate (p : Part L B μ P m) (h : 0 < μ) (E : Placement) (t : ℝ)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) :
    (motion E L t m u).f (E.f (placed t P)) = E.f (trace L t P m (1-u)) := by
  rcases m with _|⟨b,i⟩
  · rfl
  have l : 1-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1⟩
  simp only [motion,applyAt,E.readout_f,cross_place,trace,swing]
  exact congrArg E.f (congrArg (cross b t)
    (rotate_pose (L:=orient b L) (i:=i) (p.1.exchange b) (p.pos h) t l))

theorem Part.initial (p : Part L B μ P m) (h : 0 < μ) (E : Placement) (t : ℝ)
    (X : Point) : (motion E L t m 0).f X = X := by
  rcases m with _|⟨b,i⟩
  · rfl
  simp [motion,applyAt,Jacket.rotate,tilt_step_start (p.pos h)]

theorem Part.cont (p : Part L B μ P m) (h : 0 < μ) (E : Placement) (t : ℝ)
    (X : Point) : Continuous (fun u => (motion E L t m u).f X) := by
  rcases m with _|⟨b,i⟩
  · exact continuous_const

  let H := wall b (L i)
  let Y := H.bridgeFrame (cross b t (E.readout X))
  exact E.cont.comp ((cross_cont b t).comp (H.bridgeFrame.symm.continuous.comp
    ((continuous_turn 0 0 Y).comp
      ((tilt_cont (p.pos h) t).comp (continuous_const.sub continuous_id)))))

#print axioms motion
#print axioms Part.initial
#print axioms Part.cont
#print axioms Part.rotate
end TriangleTree.Book.Jacket
