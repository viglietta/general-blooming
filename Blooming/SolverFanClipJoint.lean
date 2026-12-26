import SolverFanClipSpokes
import SolverWingMarks

noncomputable section
namespace TriangleTree.FanSample.Clip
open SaddleKin (V coords sub)
open SaddleShell (Point Placement)
open Blade.Joint (Corner Entry CloseShared NearJoint line)
open Blade.Joint.Error (Close)
open Crossing (Faithful transport)
open Book.Attach (trim)
set_option maxHeartbeats 350000
variable {m : ℕ} {C : Chart m} {s : Interval} {z : cyclic C.side C.corners}
    {ι : Type} {a b : ι → Face} {e f : Entry a} {ε r : ℝ}
open Crossing.Budget
open Blade.Joint (mark)

def spoke (C : Chart m) (i : Fin m) := SaddleKin.sub (C.sample i.castSucc) C.apex

theorem foot (C : Chart m) (i : Fin m) :
    line (spoke C i) C.apex 0 = coords C.apex := by
  simp [line,coords,SaddleKin.add,SaddleKin.sm]

theorem tip_line (C : Chart m) (i : Fin m) :
    line (spoke C i) C.apex 1 = coords (C.sample i.castSucc) := by
  ext <;> simp only [line,spoke,coords,SaddleKin.add,SaddleKin.sm,SaddleKin.sub] <;> ring

theorem Moved.spoke_joint (h : Moved ε C s) (z : cyclic C.side C.corners) (i : Fin m)
    (before : e.model = (blade C s z).chain.face i.castSucc)
    (after : f.model = (blade C s z).chain.face i.succ)
    {T : Placement} (home : e.start = f.start)
    (l : b e.label = transport T e.model) (u : b f.label = transport T f.model)
    (small : SaddleMount.Pair.Small r) (paid : ε ≤ r^100)
    (sep : 1 ≤ Book.Spine.sq (coords C.apex - coords (C.sample i.castSucc))) :
    NearJoint b e f (spoke C i) C.apex (0,0) (window r) (toll r) := by
  have q : 1 ≤ SaddleKin.sq (spoke C i) := by
    have y := mark_square (spoke C i) C.apex 0 1
    rw [foot,tip_line,mark,mark,zero_mul,one_mul,zero_sub,neg_sq,
      Real.sq_sqrt (SaddleKin.sq_nn _)] at y
    rwa [y]
  obtain ⟨g,w⟩ := h.pins z i before after home l u
  have lower : 1 ≤ |mark (spoke C i) 0 - mark (spoke C i) 1| := by
    apply mark_lower (o := C.apex)
    rwa [foot,tip_line]
  have upper : |mark (spoke C i) 0| ≤ arm r := by
    have p := small.pos
    simp only [mark,zero_mul,abs_zero,arm]
    positivity
  refine ⟨zero_lt_one.trans_le q,by simp [FreeNet.Spin.valid],?_,
    ⟨0,1,ε,zero_ne_one,by rwa [foot],by rwa [tip_line],allowance_bound small paid lower upper⟩⟩
  intro p
  have fixed : FreeNet.turnAt (spoke C i) (0,0) C.apex p = p := by
    ext <;> simp only [FreeNet.turnAt,SaddleKin.transform,SaddleKin.add,SaddleKin.sub,SaddleKin.sm] <;> ring
  rw [fixed,home]

#print axioms Moved.spoke_joint
end TriangleTree.FanSample.Clip
