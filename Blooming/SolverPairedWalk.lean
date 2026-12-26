import DividerSpineBlueprint

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open SaddleShell SaddleShell.DividerMotion
open FreeNet.Distributed.Twelve.Build (Motion)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} (Z : Scheme I) (J : Tile I → Joint)

def steps : Tile I → List (Tile I) := Z.walk [] List.cons

def close (a : Joint) (P : Point) := (Motion.pose a 0).f P
def lastStep (t : ℝ) (b : Bool) (a : Joint) (P : Point) :=
  a.rotate t b 1 (close a P)

theorem start_path (j : Tile I) (P : Point) :
    (Z.transport J j).f P = (steps Z j).foldl (fun X k => close (J k) X) P := by
  by_cases e : j = Scheme.root I
  · subst j
    rw [Scheme.transport,steps,Z.walk_root,Z.walk_root]
    rfl
  obtain ⟨i,h⟩ := Z.predecessor j e
  rw [Z.transport_edge J h,show steps Z j = j :: steps Z i from Z.walk_edge _ _ h,
    List.foldl_cons]
  exact start_path i (close (J j) P)
termination_by Z.grade j
decreasing_by exact (Z.rank h).le

theorem adjust (M : Motion) (a : Joint) (t : ℝ) (b : Bool) (P : Point) :
    (M.adjust a).rotate t b 1 (M.f P) = M.f (a.rotate t b 1 P) := by
  change M.f (a.frame.symm (turn (a.dx t b) (Joint.dy t b) (a.angle 1-a.start)
    (a.frame (M.f.symm (M.f P))))) = _
  rw [M.f.symm_apply_apply]
  rfl

theorem finish_path (t : ℝ) (b : Bool) (j : Tile I) (P : Point) :
    DividerMotion.run t b 1 (Z.list J j) ((Z.transport J j).f P) =
      (steps Z j).foldl (fun X k => lastStep t b (J k) X) P := by
  by_cases e : j = Scheme.root I
  · subst j
    rw [Scheme.transport,Scheme.list,steps,Z.walk_root,Z.walk_root,Z.walk_root]
    rfl
  obtain ⟨i,h⟩ := Z.predecessor j e
  rw [Z.transport_edge J h,Z.list_edge J h,Z.ready_edge J h,DividerMotion.run,
    show steps Z j = j :: steps Z i from Z.walk_edge _ _ h,List.foldl_cons]
  change DividerMotion.run t b 1 (Z.list J i) (((Z.transport J i).adjust (J j)).rotate t b 1
    ((Z.transport J i).f (close (J j) P))) = _
  rw [adjust]
  exact finish_path t b i (lastStep t b (J j) P)
termination_by Z.grade j
decreasing_by exact (Z.rank h).le

#print axioms start_path
#print axioms finish_path
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
