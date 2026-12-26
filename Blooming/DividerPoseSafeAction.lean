import DividerPoseSafeTurn

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

namespace Scheme
variable {i j : Tile I} (σ : ℝ) (q : Blade I → ℝ)

theorem idle_move (P : V) : Angles.idle.move P = P := by
  ext <;> simp [Angles.idle,Pivot.move,transform,add,sm,sub]

theorem prevL (a : Angles I) (k : Fin (groups I)) (P : V) :
    path (a.L Z S) (2*k.val) P = Z.follow S a (DividerSpine.before false k) P := by
  unfold DividerSpine.before
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [follow]
    have e : 2*k.val = (2*(k.val-1)+1)+1 := by omega
    rw [e,path]
    have l : a.L Z S (2*(k.val-1)+1) = Angles.idle := by
      unfold Angles.L
      rw [dite_eq_right (by omega)]
    rw [l,idle_move]

theorem prevR (a : Angles I) (k : Fin (groups I)) (P : V) :
    path (a.R Z S) (2*k.val+1) P = Z.follow S a (DividerSpine.before true k) P := by
  have l : a.R Z S (2*k.val) = Angles.idle := by
    unfold Angles.R
    rw [dite_eq_right (by omega)]
  rw [path,l,idle_move]
  unfold DividerSpine.before
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [show 2*k.val = 2*(k.val-1)+2 by omega]
    rfl

theorem follow_support (s : Bool) (k : Fin (groups I)) (P : V) :
    Z.follow S (bent I σ) (some (s,k)) P =
      Z.follow S (bent I σ) (DividerSpine.before s k)
        (point (Z.action S σ q (.inl (some (s,k))) (coords P))) := by
  cases s
  · rw [follow,path,Z.prevL,←Z.turn_left]
    rfl
  · rw [follow,path,Z.prevR,←Z.turn_right]
    rfl

theorem blade_action (b : Blade I) (x : SaddlePolygon.Point) :
    Z.action S σ q (.inr b) (Z.spatial S (Front.finish Z S) (.inr b) x) =
      Z.spatial S q (.inr b) x := by
  apply (Z.frame S (.inr b)).basis.injective
  rw [action,Homeomorph.apply_symm_apply]
  rcases b with l|k
  · let H := Front.soundL Z S l
    have e := H.compare (Front.flat .left ((Z.board S).row l)) (q (.inl l)) x
    rw [H.flat_angle] at e
    exact e
  · let H := Front.soundR Z S k
    have e := H.compare (Front.flat .right ((Z.board S).col k)) (q (.inr k)) x
    rw [H.flat_angle] at e
    exact e

theorem follow_edge (h : Z.link i j) (x : SaddlePolygon.Point) :
    Z.shifted S (bent I σ) q j x =
    coords (Z.follow S (bent I σ) (Z.host i)
      (point (Z.action S σ q j (Z.spatial S (Front.finish Z S) j x)))) := by
  rcases i with i|i <;> rcases j with j|j
  · obtain ⟨s,k,rfl,rfl⟩ := h
    exact congrArg coords (Z.follow_support S σ q s k (S.leftChain.onto r x))
  · change i = Z.D.mount j at h
    subst i
    rw [Z.blade_action]
    rfl
  · exact False.elim h
  · exact False.elim h

#print axioms follow_edge
end Scheme
end FreeNet.Distributed.Twelve
