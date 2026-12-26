import DividerSpineShell

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open SaddleShell SaddleShell.DividerMotion Build
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} {Z : Scheme I} {S : Scale I r D}

namespace Joints

def SameStart (A B : Z.Joints S) := ∀ i, (A.get i).start = (B.get i).start

namespace SameStart
variable {A B : Z.Joints S} (h : A.SameStart B)

private theorem motion_eq {a b : Motion} (e : ∀ P, a.f P = b.f P) : a = b := by
  have g : a.f = b.f := Homeomorph.ext e
  cases a; cases b; congr

include h

theorem pose (i : Tile I) : Motion.pose (A.get i) 0 = Motion.pose (B.get i) 0 := by
  apply motion_eq
  intro P
  rw [Motion.pose_start,Motion.pose_start,A.frame,B.frame,h i]

theorem transport : Z.transport A.get = Z.transport B.get := by
  have g : (fun i (M : Motion) => M.comp (Motion.pose (A.get i) 0)) =
      (fun i M => M.comp (Motion.pose (B.get i) 0)) := by
    funext i M
    rw [h.pose]
  rw [Scheme.transport,Scheme.transport,g]

theorem panel (i : Tile I) : A.build.panel i = B.build.panel i := by
  change (Z.transport A.get i).place _ = (Z.transport B.get i).place _
  rw [h.transport]

theorem ready (i : Tile I) : (Z.ready A.get i).frame = (Z.ready B.get i).frame := by
  change (Z.transport A.get _).f.symm.trans (A.get i).frame =
    (Z.transport B.get _).f.symm.trans (B.get i).frame
  rw [h.transport,A.frame,B.frame]

theorem rotate (i : Tile I) (t : ℝ) (rear : Bool) (P : Point) :
    (Z.ready A.get i).rotate t rear 1 P = (Z.ready B.get i).rotate t rear 1 P := by
  have e : (Z.ready A.get i).start = (Z.ready B.get i).start := h i
  rw [Joint.rotate,Joint.rotate,h.ready,(Z.ready A.get i).finish,(Z.ready B.get i).finish,
    Joint.dx,Joint.dx,e]

theorem final_run (i : Tile I) (t : ℝ) (rear : Bool) (P : Point) :
    DividerMotion.run t rear 1 (Z.list A.get i) P = DividerMotion.run t rear 1 (Z.list B.get i) P := by
  by_cases e : i = root I
  · subst i
    rw [Scheme.list,Scheme.list,Z.walk_root,Z.walk_root]
  obtain ⟨j,w⟩ := Z.predecessor i e
  rw [Z.list_edge _ w,Z.list_edge _ w,DividerMotion.run,DividerMotion.run,h.rotate,
    final_run j]
termination_by Z.grade i
decreasing_by exact (Z.rank w).le

omit h in
theorem length (A : Z.Joints S) (i : Tile I) : (Z.list A.get i).length = Z.grade i := by
  by_cases e : i = root I
  · subst i
    rw [Scheme.list,Z.walk_root]
    rfl
  obtain ⟨j,w⟩ := Z.predecessor i e
  rw [Z.list_edge _ w,List.length_cons,length A j,Z.rank w]
termination_by Z.grade i
decreasing_by exact (Z.rank w).le

theorem ends {i j : Tile I} (w : Z.link i j) :
    (A.pair w).ends = (B.pair w).ends := by
  have ea (b : Bool) : (A.plate i).corner (parentEdge Z S w) b =
      (B.plate i).corner (parentEdge Z S w) b := by
    exact congrArg (fun M : Motion => (M.place (Z.planar S i)).corner (parentEdge Z S w) b)
      (congrFun h.transport i)
  have eb (b : Bool) : (A.plate j).corner (childEdge Z S w) b =
      (B.plate j).corner (childEdge Z S w) b := by
    exact congrArg (fun M : Motion => (M.place (Z.planar S j)).corner (childEdge Z S w) b)
      (congrFun h.transport j)
  ext b
  have c : Function.Injective ((B.plate j).corner (childEdge Z S w)) := by
    rintro (_|_) (_|_) z <;> try rfl
    · exact (Matched.corner_ne _ _ z).elim
    · exact (Matched.corner_ne _ _ z.symm).elim
  apply c
  exact (eb _).symm.trans (((A.pair w).matching b).symm.trans
    ((ea b).trans ((B.pair w).matching b)))

theorem far {i j : Tile I} (w : Z.link i j) (b : Bool) :
    (Z.planar S j).angle (childEdge Z S w) ((A.pair w).ends b) =
      (Z.planar S j).angle (childEdge Z S w) ((B.pair w).ends b) := by
  rw [h.ends]

#print axioms far
#print axioms final_run
end SameStart
end Joints
end FreeNet.Distributed.Twelve.Scheme
