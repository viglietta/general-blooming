import StripPositiveSeed

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip (value parameter fresh)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane carryPlanes carry_dot carry_fresh)
open SaddleMount.Strip.Positive (len len_sq nonneg)
open Socket (Near within tangent_fixed fixed entryTest headAt depth)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {l j : ℕ} {i : Tile J}

theorem blade_away (b : Blade J) (v : Fin (sideCount J (.inr b)))
    (g : ∀ q, ∀ h : (build J).link q (.inr b), ¬ Touch (inner J q (.inr b) h) v) :
    v.val ≠ 1 ∧ v.val + 1 ≠ sideCount J (.inr b) := by
  let i : Tile J := .inr b
  have u := (incidence J i (by simp [i,Scheme.root])).1
  let a := inner J (parent J i) i u
  have e : a.val = 0 := blade_head J b
  have s : 3 ≤ sideCount J i := (sizes J i).1
  have z : (step a).val = 1 := by rw [step_eq,e,ite_eq_left (by omega)]
  have w : (back a).val = sideCount J i-1 := by rw [back_eq,ite_eq_left e]
  have h : ¬ Touch a v := g _ u
  constructor
  · intro t
    exact h (.inl (Fin.ext (t.trans z.symm)))
  intro t
  exact h (.inr (Fin.ext (by rw [w]; unfold i; omega)))

theorem panel_seed (f : Level J l j) (i : Tile J) (v : Fin (sideCount J i)) (u : Free J i v.val)
    (g : ∀ q, ∀ h : (build J).link q i, ¬ Touch (inner J q i h) v) :
    ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 (foldedPlane J j i).1 = 0 ∧
      sidePlane J j i v.val = fresh (parameter (accuracy J j)) (foldedPlane J j i) n := by
  have r := rim_tangent f.room.digits v
  rw [free_read j u]
  rcases i with t|b
  · change ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 (stand J j t).1 = 0 ∧
      band J j t (rimRaw J (.inl t) v.val) =
      fresh (parameter (accuracy J j)) (stand J j t) n
    rw [band,localBand,offsetSide,Socket.intervalSide,head_restart t v u g,
      Socket.shift,sub_self,add_zero]
    exact Socket.carried_start (march J j t) r.1.unit r.2 (accuracy J j)
  obtain ⟨a,c⟩ := blade_away b v g
  change ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 (plate J j b).1 = 0 ∧
    bladeWall J j b v.val = fresh (parameter (accuracy J j)) (plate J j b) n
  rw [bladeWall,ite_eq_right a,ite_eq_right c,innerWall,carry_fresh]
  refine ⟨carryPlanes (march J j (owner J b))
    (tangentPlane (fixedBlade J j b) (rimRaw J (.inr b) v.val) (accuracy J j)),
    (carry_dot _ _ _).trans r.1.unit,?_,rfl⟩
  exact (carry_dot _ _ (fixedBlade J j b)).trans r.2

#print axioms panel_seed
end PairedInteger.Strip.Topology
