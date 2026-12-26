import StripTopologyPhysical
import StripPositiveInput

noncomputable section
namespace PairedInteger.Strip.Topology.Assembly
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.Strip.Positive
open SaddleShell (Point UnitRange)
open SaddleShell.DividerMotion
open DividerTree.Slabs
open scoped Classical
set_option maxHeartbeats 540000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {I : SingleCut.Instance n} {ε M μ η δ u : ℝ}
    {B : Setup (build I) (explicit_scale I) ε M} {A : Assembly I}

structure Aligned (A : Assembly I) (B : Setup (build I) (explicit_scale I) ε M) : Prop where
  axis : ∀ j, j ≠ Scheme.root I → (A.joint j).frame = (B.F j).basis
  base : ∀ j, j ≠ Scheme.root I → (A.joint j).start = B.base j
  traced : ∀ i, ∀ P ∈ (A.surface i).front, Traced (build I) (explicit_scale I) ε i P
  dock : ∀ P, (B.F (Scheme.root I)).basis ((A.surface (Scheme.root I)).frame.f P) =
    SaddleShell.bridgeCoordinates ((A.surface (Scheme.root I)).side A.rootEdge) P

namespace Aligned
variable (a : Aligned A B) (b : Budget (build I) (explicit_scale I) ε M η)
    (w : Script (build I) (explicit_scale I))

def alignedJoint (J K : Joint) := J.frame = K.frame ∧ J.start = K.start

include a in
theorem atJoint {i j : Tile I} (e : (build I).link i j) :
    alignedJoint (A.joint j) (B.get w j) :=
  ⟨(a.axis j (parent_iff.mp e).1).trans ((B.child (parent_iff.mp e).1).trans (B.frame w j).symm),
    (a.base j (parent_iff.mp e).1).trans (B.initial w j).symm⟩

include a in
theorem path (i : Tile I) :
    List.Forall₂ alignedJoint (A.blueprint.path i) (B.walk w i) := by
  by_cases e : i = Scheme.root I
  · subst i
    rw [B.root w,show A.blueprint.path (Scheme.root I) = [] from A.blueprint.root]
    exact .nil
  obtain ⟨j,h⟩ := (build I).predecessor _ e
  rw [A.blueprint.path_eq j i h,B.step w h]
  exact .cons (a.atJoint w h) (path j)
termination_by (build I).grade i
decreasing_by exact ((build I).rank h).le

theorem angle_eq {J K : Joint} (e : alignedJoint J K) (z : u = 0 ∨ u = 1) :
    J.angle u = K.angle u := by
  rcases z with rfl|rfl
  · rw [J.zero,K.zero,e.2]
  rw [J.finish,K.finish]

theorem same {L T : List Joint} (h : List.Forall₂ alignedJoint L T) (z : u = 0 ∨ u = 1)
    (t : ℝ) (rear : Bool) (P : Point) : run t rear u L P = run t rear u T P := by
  induction h generalizing P with
  | nil => rfl
  | @cons J K l r e _ ih =>
    rw [SaddleShell.DividerMotion.run,SaddleShell.DividerMotion.run,ih]
    have d : J.rotate t rear u P = K.rotate t rear u P := by
      rw [Joint.rotate,Joint.rotate,angle_eq e z,Joint.dx,Joint.dx,e.1,e.2]
    rw [d]

theorem brief {L T : List Joint} (h : List.Forall₂ alignedJoint L T) (z : u = 0 ∨ u = 1)
    (m : Shallow T u) : Shallow L u := by
  obtain ⟨σ,s,r,c⟩ := m
  refine ⟨σ,s,by rw [h.length_eq]; exact r,?_⟩
  clear r
  induction h with
  | nil => simp
  | @cons J K l r e _ ih =>
    intro F hf
    rcases List.mem_cons.mp hf with h|h
    · subst F
      rw [angle_eq e z,e.2]
      exact c K (by simp)
    exact ih (fun G hg => c G (List.mem_cons_of_mem _ hg)) F h

include a b in
theorem safe (z : u = 0 ∨ u = 1) : A.blueprint.Safe η u := by
  let f := direct (build I) (explicit_scale I)
  have h : u ∈ UnitRange := by rcases z with rfl|rfl <;> constructor <;> norm_num
  have g : Front.Stage (build I) (explicit_scale I) (f.q u) := by
    rcases z with rfl|rfl
    · rw [f.start]
      exact Front.start_stage _ _
    rw [f.finish]
    exact Front.stop_stage _ _
  constructor
  · intro i j e
    have d := a.atJoint f e
    change Active (A.joint j).start ((A.joint j).angle u)
    rw [angle_eq d z,d.2]
    exact B.active f h j
  · exact fun i _ e => brief (a.path f i) z (B.shallow f h b.small b.shallow e)
  · intro i j ne v l P hp Q hq
    rw [same (a.path f i) z,same (a.path f j) z]
    exact B.clear f (t:=0) b h g ne v l (a.traced i P hp) (a.traced j Q hq)
  intro i ne P hp Q hq
  rw [same (a.path f i) z]
  apply dock_apart (P:=P) b.pos.le _ (B.dock f (t:=0) b h g ne (a.traced i Q hq))
  obtain ⟨⟨x,y⟩,_,w,rfl⟩ := hp
  change ((B.F (Scheme.root I)).basis ((A.surface (Scheme.root I)).frame.f (x,y,0))).1 = 0
  rw [a.dock]
  simp only [SaddleShell.bridgeCoordinates,SaddleShell.excess]
  change ((A.surface (Scheme.root I)).side A.rootEdge).slack x y 0 = 0 at w
  unfold SaddleShell.Side.slack at w
  linarith only [w]

def landing : A.blueprint.Landing η where
  frame := (B.F (Scheme.root I)).basis
  rigid := (B.F (Scheme.root I)).rigid
  root := a.dock
  far i ne P p := by
    let f := direct (build I) (explicit_scale I)
    rw [same (a.path f i) (.inr rfl)]
    exact B.dock f (t:=0) b ⟨zero_le_one,le_rfl⟩
      (by rw [f.finish]; exact Front.stop_stage _ _) ne (a.traced i P p)

#print axioms safe
#print axioms landing
end Aligned
end PairedInteger.Strip.Topology.Assembly
end
