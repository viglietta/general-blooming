import ShellPhase

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

def cross (b : Bool) (t : ℝ) (P : Point) : Point :=
  (P.1,P.2.1,if b then t-P.2.2 else P.2.2)

def wall (b : Bool) (I : Side) : Side :=
  ⟨I.a,I.b,if b then I.h+I.shift else I.h,if b then -I.shift else I.shift,I.unit⟩

@[simp] theorem cross_twice (b : Bool) (t : ℝ) (P : Point) :
    cross b t (cross b t P) = P := by cases b <;> simp [cross]

@[simp] theorem cross_place (b : Bool) (t : ℝ) (P : Point) :
    cross b t (placed t P) = placed t (cross b 1 P) := by
  cases b <;> simp [cross,placed,sub_mul]

@[simp] theorem cross_dist (b : Bool) (t : ℝ) (P Q : Point) :
    sqDist (cross b t P) (cross b t Q) = sqDist P Q := by
  cases b <;> simp [cross,sqDist]; ring

theorem cross_inj (b : Bool) (t : ℝ) : Function.Injective (cross b t) :=
  Function.LeftInverse.injective (g:=cross b t) (cross_twice b t)

theorem cross_cont (b : Bool) (t : ℝ) : Continuous (cross b t) := by
  unfold cross
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

@[simp] theorem wall_slack (b : Bool) (I : Side) (P : Point) :
    (wall b I).slack P.1 P.2.1 (cross b 1 P).2.2 = I.slack P.1 P.2.1 P.2.2 := by
  cases b <;> simp [wall,Side.slack,cross]; ring

def orient (b : Bool) (L : ι → Side) (i : ι) := wall b (L i)

def RimAt (L : ι → Side) (i : ι) (P : Point) :=
  OnSide L i P.1 P.2.1 P.2.2

theorem cross_cell (b : Bool) (m : P ∈ cell L) :
    cross b 1 P ∈ cell (orient b L) := by
  refine ⟨?_,fun i => ?_⟩
  · have w : P.2.2 ∈ Set.Icc (0:ℝ) 1 := m.1
    cases b
    · exact w
    change 1-P.2.2 ∈ Set.Icc (0:ℝ) 1
    exact ⟨sub_nonneg.mpr w.2,sub_le_self _ w.1⟩
  change 0 ≤ (wall b (L i)).slack P.1 P.2.1 (cross b 1 P).2.2
  rw [wall_slack]
  exact m.2 i

theorem RimAt.exchange (m : RimAt L i P) (b : Bool) :
    RimAt (orient b L) i (cross b 1 P) :=
  ⟨cross_cell b m.1,(wall_slack b (L i) P).trans m.2⟩

def swing (b : Bool) (I : Side) (t τ : ℝ) (P : Point) :=
  cross b t (pose (wall b I) t τ (cross b 1 P))

@[simp] theorem swing_face (b : Bool) (I : Side) (t τ : ℝ) (P : Point) :
    cross b t (swing b I t τ P) = pose (wall b I) t τ (cross b 1 P) :=
  cross_twice _ _ _

theorem swing_start (w : 0 < (wall b I).shift) (t : ℝ) (P : Point) :
    swing b I t 1 P = placed t P := by
  rw [swing,pose_start w,cross_place,cross_twice]

theorem swing_rigid (b : Bool) (m : RimAt L i P) (n : RimAt L i Q)
    (t : ℝ) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    sqDist (swing b (L i) t τ P) (swing b (L i) t τ Q) =
      sqDist (placed t P) (placed t Q) := by
  rw [swing,swing,cross_dist,
    pose_rigid (I:=wall b (L i)) (m.exchange b).2 (n.exchange b).2 t v,
    ← cross_place,← cross_place,cross_dist]

theorem swing_cont (b : Bool) (I : Side) (t : ℝ) (P : Point) :
    Continuous (fun u => swing b I t (1-u) P) :=
  (cross_cont b t).comp ((pose_continuous (wall b I) t (cross b 1 P)).comp
    (continuous_const.sub continuous_id))

#print axioms swing_rigid
#print axioms swing_start
#print axioms swing_cont
end TriangleTree.Book.Jacket
