import StripPositiveTable
import StripSocketRaw
import StripTopologyRestart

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

theorem rim_box (h : digitsNeeded J + 1 ≤ accuracy J j) (v : Fin (sideCount J i)) :
    within (accuracy J j) (label J i v.val) := by
  change SaddleKin.sq (Socket.asV (label J i v.val)) ≤ _
  rw [←len_sq]
  apply pow_le_pow_left₀ (nonneg _) ((nominal_box J i v).trans _) 2
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

theorem rim_tangent (h : digitsNeeded J + 1 ≤ accuracy J j) (v : Fin (sideCount J i)) :
    let k := accuracy J j
    let A := rootPlane (rawFace J i) k
    let N := tangentPlane A (rimRaw J i v.val) k
    Near (normalBits k) (rimRaw J i v.val) N ∧ dot N.1 A.1 = 0 := by
  have z := rim_box h v
  have w := fixed (raw_nonzero J i) (face_level J i v.val) z le_rfl
  obtain ⟨u,b,a⟩ := rim_valid J i v.isLt
  exact tangent_fixed w a b u.1 z le_rfl

theorem next_away {d : ℕ} {a b : Fin d} (h : ¬ Touch a b) (w : b ≠ a) :
    b.val ≠ a.val ∧ (step b).val ≠ a.val ∧ b.val ≠ (step a).val ∧
      (step b).val ≠ (step a).val := by
  refine ⟨fun e => w (Fin.ext e),?_,fun e => h (.inl (Fin.ext e)),?_⟩
  · intro e
    exact h (.inr (by rw [←show step b = a from Fin.ext e,back_step]))
  intro e
  exact w (by rw [←back_step b,Fin.ext e,back_step])

theorem away_from_hinge (v : Fin (sideCount J i)) (f : Free J i v.val)
    (q : Tile J) (u : (build J).link q i) (g : ¬ Touch (inner J q i u) v) :
    value (label J i (sides J i).2) (rimRaw J i v.val) < 0 ∧
    value (label J i (nextId (sideCount J i) (sides J i).2)) (rimRaw J i v.val) < 0 := by
  let a := inner J q i u
  have w : v ≠ a := by
    rintro rfl
    exact f i (branch (parent_iff.mp u).1).2
  obtain ⟨k,p,r,s⟩ := next_away g w
  have b := (rim_valid J i v.isLt).1.2.2
  rw [next_step] at b
  exact ⟨b _ a.isLt k p,by
    change value (label J i (successor J i a.val)) _ < 0
    rw [next_step]
    exact b _ (step a).isLt r s⟩

theorem head_restart (t : DividerTree.Support (groups J)) (v : Fin (sideCount J (.inl t)))
    (f : Free J (.inl t) v.val)
    (g : ∀ q, ∀ h : (build J).link q (.inl t), ¬ Touch (inner J q (.inl t) h) v) :
    headAt J t (rimRaw J (.inl t) v.val) = depth t := by
  rcases t with _|⟨d,w⟩
  · exact Socket.head_at_root J _
  let p : Tile J := .inl (some (d,w))
  have u := (incidence J p (by simp [p,Scheme.root])).1
  obtain ⟨a,b⟩ := away_from_hinge v f _ u (g _ u)
  rw [Socket.head_before,ite_eq_right]
  · rfl
  simp only [entryTest,decide_eq_true_eq]
  exact mul_ne_zero a.ne b.ne

#print axioms head_restart
end PairedInteger.Strip.Topology
