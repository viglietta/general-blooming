import DividerPoseCross
import DividerBoard

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.DividerPose SaddlePolygon
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} {Z : Scheme I}

structure Pose (I : SingleCut.Instance n) where
  s : Row I → ℝ
  t : Col I → ℝ
  L : ℕ → Pivot
  R : ℕ → Pivot

namespace Pose
variable (P : Pose I) (B : Board Z r) (l : Row I) (k : Col I)

def scene : Scene where
  r := r
  i := (B.row l).i
  j := (B.col k).i
  A := (B.row l).A
  B := (B.col k).A
  s := P.s l
  t := P.t k
  L := P.L
  R := P.R
  m := DividerTree.phase (Z.D.mount (.inl l))
  n := DividerTree.phase (Z.D.mount (.inr k))

def xyz (p : SaddleKin.V) : SaddleShell.Point := (p.x,p.y,p.z)

def put : Blade I → Point → SaddleShell.Point :=
  Sum.elim
    (fun l v => xyz (path P.L (DividerTree.phase (Z.D.mount (.inl l)))
      (leftLocal r (B.row l).i (B.row l).A (P.s l) v.1 v.2)))
    (fun k v => xyz (path P.R (DividerTree.phase (Z.D.mount (.inr k)))
      (rightLocal r (B.col k).i (B.col k).A (P.t k) v.1 v.2)))

def picture : Divider.Picture (Blade I) := ⟨B.generators,P.put B⟩

def Collision : Prop :=
  ∃ a ∈ interior (convexHull ℝ (B.generators (.inl l))),
  ∃ b ∈ interior (convexHull ℝ (B.generators (.inr k))),
    P.put B (.inl l) a = P.put B (.inr k) b

theorem not_safe (e : P.Collision B l k) : ¬(P.picture B).Safe := by
  obtain ⟨a,u,b,v,w⟩ := e
  exact fun safe => safe (.inl l) (.inr k) (by simp) a u b v w

theorem capture (a : k ∈ Z.P.totalL l) (b : l ∈ Z.P.totalR k)
    (hs : (fstBand (entry I l k)).Contains (P.s l))
    (ht : (sndBand (entry I l k)).Contains (P.t k))
    (hit : (P.scene B l k).Hit (B.shift l k)) : P.Collision B l k := by
  unfold Scene.Hit at hit
  obtain ⟨X,hX,eq,hl,hr⟩ := hit
  simp only [Scene.devL, Scene.devR, Scene.left, Scene.right, Scene.rawL, Scene.rawR,
    frontL,frontR,scene] at hl hr eq
  let i := (B.row l).i
  let j := (B.col k).i
  let A : Point := (y r j (P.t k) X,z r i j (P.t k) X)
  let Q : Point := (u r i (P.s l) X,w r i j (P.s l) X)
  have hitL : (B.leftStrip l).Strike k A := by
    refine ⟨⟨P.t k,X 0,ht,hX 0,rfl⟩,?_⟩
    change GuardChord.Crossing r (B.shift l k)
      ((B.row l).s*A.2 - (level r i j+slope r j*(A.1-j)))
    rw [B.left,one_mul]
    exact hl
  have hitR : (B.rightStrip k).Strike l Q := by
    refine ⟨⟨P.s l,X 1,hs,hX 1,rfl⟩,?_⟩
    change GuardChord.Crossing r (B.shift l k)
      ((B.col k).s*Q.2 - (level r j i+slope r i*(Q.1-i)))
    rw [B.right,neg_one_mul]
    exact hr
  refine ⟨A,?_,Q,?_,?_⟩
  · simp only [Board.generators, Sum.elim_inl]
    exact (B.bladeL l).capture k a A hitL
  · simp only [Board.generators, Sum.elim_inr]
    exact (B.bladeR k).capture l b Q hitR
  · simp only [put,Sum.elim_inl,Sum.elim_inr,A,Q,i,j]
    exact congrArg xyz eq

variable {T : ℕ → ℝ}

theorem ordinary (e : (P.scene B l k).Ready D T) {a b}
    (test : entry I l k = some (a,b)) (hs : a.Contains (P.s l)) (ht : b.Contains (P.t k)) :
    P.Collision B l k := by
  have present : (entry I l k).isSome := by rw [test]; rfl
  apply P.capture B l k
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩)
  · rw [test]; exact hs
  · rw [test]; exact ht
  · rw [B.ordinary test]
    exact e.ordinary

theorem wall (e : (P.scene B l k).Ready D T) (test : Z.P.guard l k)
    (hit : (P.scene B l k).Hit (B.wall l k/40)) : P.Collision B l k := by
  have empty : entry I l k = none := Z.P.unused test
  apply P.capture B l k
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩)
  · rw [empty]; exact abs_le.mp e.left.signal
  · rw [empty]; exact abs_le.mp e.right.signal
  · rw [Board.shift,ite_eq_left test]
    exact hit

theorem left_wall (e : (P.scene B l k).Ready D T) (test : Z.P.guard l k)
    (a : (P.scene B l k).m=(P.scene B l k).n+1)
    (b : B.wall l k=T (P.scene B l k).n) (floor : r^45 ≤ B.wall l k)
    (lever : let h := P.L (P.scene B l k).n
             h.sn*h.arm (B.row l).i (B.col k).i ≤ -(49/100)*B.wall l k) :
    P.Collision B l k := by
  rw [b] at floor lever
  apply P.wall B l k e test
  rw [b]
  exact e.left_wall a floor lever

theorem right_wall (e : (P.scene B l k).Ready D T) (test : Z.P.guard l k)
    (a : (P.scene B l k).n=(P.scene B l k).m+1)
    (b : B.wall l k=T (P.scene B l k).m) (floor : r^45 ≤ B.wall l k)
    (lever : let h := P.R (P.scene B l k).m
             h.sn*h.arm (B.row l).i (B.col k).i ≥ (49/100)*B.wall l k) :
    P.Collision B l k := by
  rw [b] at floor lever
  apply P.wall B l k e test
  rw [b]
  exact e.right_wall a floor lever

#print axioms ordinary
#print axioms left_wall
#print axioms right_wall
end Pose
end FreeNet.Distributed.Twelve
