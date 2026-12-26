import StripRobustExit

noncomputable section
namespace FreeNet.Distributed.Twelve.Pose
open SaddleMount SaddleMount.DividerPose SaddlePolygon
open DividerSolve (Vec)
open SaddleKin (V)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ} {Z : Scheme I}
  (P : Pose I) (B : Board Z r) (l : Row I) (k : Col I)

def testL (X : Vec) : Point :=
  (y r (B.col k).i (P.t k) X,z r (B.row l).i (B.col k).i (P.t k) X)

def testR (X : Vec) : Point :=
  (u r (B.row l).i (P.s l) X,w r (B.row l).i (B.col k).i (P.s l) X)

structure Shadow where
  put : Blade I → Point → V
  linear : ∀ b p q v (a : ℝ), put b (p+a • (q-v)) = SaddleMount.DividerPose.mix (put b p) (put b q) (put b v) a
  nearL : ∀ l k X, Inside X → Scene.error r (put (.inl l) (P.testL B l k X)) ((P.scene B l k).left X)
  nearR : ∀ l k X, Inside X → Scene.error r (put (.inr k) (P.testR B l k X)) ((P.scene B l k).right X)

namespace Shadow

variable {P B} (G : P.Shadow B)

def patch (l : Row I) (k : Col I) : Scene.Patch (P.scene B l k) where
  left X := G.put (.inl l) (P.testL B l k X)
  right X := G.put (.inr k) (P.testR B l k X)
  L X Y a := by
    rw [←G.linear]
    congr 1
    ext <;> simp [testL,y,z] <;> ring
  R X Y a := by
    rw [←G.linear]
    congr 1
    ext <;> simp [testR,u,w] <;> ring
  nearL := G.nearL l k
  nearR := G.nearR l k

def Clear : Prop :=
  ∀ l k, ∀ a ∈ convexHull ℝ (B.generators (.inl l)), ∀ b ∈ convexHull ℝ (B.generators (.inr k)),
    G.put (.inl l) a ≠ G.put (.inr k) b

theorem buffered (h : G.Clear) : P.Buffered B := by
  intro l k a b hs ht
  refine ⟨G.patch l k,?_⟩
  rintro ⟨X,hX,eq,hl,hr⟩
  simp only [Scene.devL, Scene.devR, Scene.left, Scene.right, Scene.rawL, Scene.rawR,
    frontL,frontR,scene] at hl hr
  let i := (B.row l).i
  let j := (B.col k).i
  let A := P.testL B l k X
  let Q := P.testR B l k X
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
  exact h l k A (interior_subset ((B.bladeL l).capture k a A hitL))
    Q (interior_subset ((B.bladeR k).capture l b Q hitR)) eq

end Shadow
end FreeNet.Distributed.Twelve.Pose
end
