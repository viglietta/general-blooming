import WeldPath
import WeldValidShape

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing SaddleShell.DividerMotion SaddleShell.Crease
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Patch

private theorem positive {K : Point} (hk : K ≠ 0) : dot3 K K ≠ 0 := by
  intro e
  apply hk
  unfold dot3 at e
  have h₁ := sq_nonneg K.1
  have h₂ := sq_nonneg K.2.1
  have h₃ := sq_nonneg K.2.2
  exact Prod.ext (show K.1 = 0 by nlinarith)
    (Prod.ext (show K.2.1 = 0 by nlinarith) (show K.2.2 = 0 by nlinarith))

private theorem diff_ne {X Y : Point} (h : X ≠ Y) : sub3 X Y ≠ 0 := by
  intro e
  apply h
  simp only [sub3,Prod.ext_iff,Prod.fst_zero,
    Prod.snd_zero,sub_eq_zero] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

private theorem dot_mix (K Q X Y : Point) (a : ℝ) :
    dot3 K (sub3 Q (mix3 X Y a)) =
      dot3 K (sub3 Q X) - a * dot3 K (sub3 Y X) := by
  simp only [dot3,sub3,mix3]
  ring

private theorem dot_mix₂ (K Q X Y Z : Point) (a b : ℝ) :
    dot3 K (sub3 Q (mix3 (mix3 X Y (2*a)) (mix3 X Z (2*b)) (1/2))) =
      dot3 K (sub3 Q X) - a * dot3 K (sub3 Y X) - b * dot3 K (sub3 Z X) := by
  simp only [dot3,sub3,mix3]
  ring

theorem span {S T : Set Point} (h : PlanarFace (S ∪ T)) (b : HasTriangle S)
    {Q : Point} (hq : Q ∈ T) :
    ∃ X ∈ S, ∃ Y ∈ S, ∃ Z ∈ S, ∃ a b : ℝ,
      Q = mix3 (mix3 X Y a) (mix3 X Z b) (1/2) := by
  obtain ⟨U,V,uv,plane⟩ := h
  obtain ⟨X,hx,Y,hy,Z,hz,xy,z⟩ := b
  let N := sub3 U V
  have nu : dot3 N (sub3 Y X) = 0 :=
    (JointLine.on_plane (plane X (.inl hx))).mp (plane Y (.inl hy))
  have nv : dot3 N (sub3 Z X) = 0 :=
    (JointLine.on_plane (plane X (.inl hx))).mp (plane Z (.inl hz))
  have nw : dot3 N (sub3 Q X) = 0 :=
    (JointLine.on_plane (plane X (.inl hx))).mp (plane Q (.inr hq))
  let u := sub3 Y X
  let d := JointLine.direction N u
  have nn : N ≠ 0 := diff_ne uv
  have un : u ≠ 0 := diff_ne (Ne.symm xy)
  have hv : volume N u d ≠ 0 := JointLine.nonzero_direction un (positive nn)
    (show dot3 u N = 0 by
      change dot3 N u = 0 at nu
      unfold dot3 at nu ⊢
      linarith)
  have du : dot3 d (sub3 Y X) = 0 := by
    change dot3 (JointLine.direction N u) u = 0
    simp only [JointLine.direction,dot3]
    ring
  have uu : dot3 u (sub3 Y X) ≠ 0 := positive un
  have dv : dot3 d (sub3 Z X) ≠ 0 := by
    intro bad
    apply z (dot3 u (sub3 Z X) / dot3 u (sub3 Y X))
    apply basis_test hv
    · rw [dot_mix,nv,nu,mul_zero,sub_zero]
    · rw [dot_mix,div_mul_cancel₀ _ uu,sub_self]
    · rw [dot_mix,bad,du,mul_zero,sub_zero]
  let b := dot3 d (sub3 Q X) / dot3 d (sub3 Z X)
  let a := (dot3 u (sub3 Q X) - b * dot3 u (sub3 Z X)) / dot3 u (sub3 Y X)
  refine ⟨X,hx,Y,hy,Z,hz,2*a,2*b,basis_test hv ?_ ?_ ?_⟩
  · rw [dot_mix₂,nw,nu,nv,mul_zero,mul_zero,sub_zero,sub_zero]
  · dsimp only [a]
    rw [dot_mix₂,div_mul_cancel₀ _ uu]
    ring
  · dsimp only [b]
    rw [dot_mix₂,du,mul_zero,sub_zero,div_mul_cancel₀ _ dv,sub_self]

private theorem mix_plane {P Q X Y : Point} (h : sqDist X P = sqDist X Q)
    (g : sqDist Y P = sqDist Y Q) (a : ℝ) :
    sqDist (mix3 X Y a) P = sqDist (mix3 X Y a) Q := by
  rw [Corner.symmetry,Placement.mix_dist,Corner.symmetry (mix3 X Y a),Placement.mix_dist,
    Corner.symmetry P X,Corner.symmetry P Y,Corner.symmetry Q X,Corner.symmetry Q Y,h,g]

end Patch

theorem planar_trans {A B C : Set Point} (ab : PlanarFace (A ∪ B)) (bc : PlanarFace (B ∪ C))
    (b : HasTriangle B) : PlanarFace (A ∪ C) := by
  obtain ⟨P,Q,pq,H⟩ := ab
  refine ⟨P,Q,pq,?_⟩
  intro W hw
  rcases hw with h|h
  · exact H W (.inl h)
  obtain ⟨X,hx,Y,hy,Z,hz,a,c,rfl⟩ := Patch.span bc b h
  exact Patch.mix_plane (Patch.mix_plane (H X (.inr hx)) (H Y (.inr hy)) a)
    (Patch.mix_plane (H X (.inr hx)) (H Z (.inr hz)) c) _

namespace Patch

variable {S T : Set Point} {g : Point → Point} {P P' Q Q' : Point}

def Compatible (S : Set Point) (g : Point → Point) (P P' : Point) : Prop :=
  ∀ X ∈ S, sqDist P' (g X) = sqDist P X

def Forced (S : Set Point) (g : Point → Point) (Q Q' : Point) : Prop :=
  ∀ P P', Compatible S g P P' → sqDist P' Q' = sqDist P Q

theorem Forced.on_set (g : Point → Point) (hq : Q ∈ S) : Forced S g Q (g Q) :=
  fun _ _ cp => cp Q hq

theorem Forced.compatible (h : Forced S g Q Q') (rig : IsRigid S g) :
    Compatible S g Q Q' := by
  intro X hx
  rw [Corner.symmetry,Corner.symmetry Q X]
  exact h X (g X) (rig X hx)

theorem Forced.mix (h : Forced S g P P') (k : Forced S g Q Q') (rig : IsRigid S g) (a : ℝ) :
    Forced S g (mix3 P Q a) (mix3 P' Q' a) := by
  intro R R' cr
  rw [Placement.mix_dist,Placement.mix_dist,h R R' cr,k R R' cr,k P P' (h.compatible rig)]

theorem extend (plane : PlanarFace (S ∪ T)) (tri : HasTriangle S) (rig : IsRigid S g)
    (hp : Compatible S g P P') (hq : Compatible S g Q Q') (q : Q ∈ T) :
    sqDist P' Q' = sqDist P Q := by
  obtain ⟨X,hx,Y,hy,Z,hz,a,b,rfl⟩ := span plane tri q
  have x := Forced.on_set g hx
  have h := (x.mix (Forced.on_set g hy) rig a).mix (x.mix (Forced.on_set g hz) rig b) rig (1/2)
  have eq := FiniteDrawing.equal ((h _ _ hq).trans (by simp [sqDist]))
  rw [eq]
  exact h _ _ hp

end Patch

variable {f : File} {r : ContactPolicy} {M : Motion (solid f) r} {i j : Rows f}

theorem patch_planar (h : Valid f) (i : Rows f) :
    PlanarFace {Q | ∃ j, Relation.ReflTransGen (seam f) i j ∧ Q ∈ polygon (solid f) j} := by
  obtain ⟨P,R,pr,plane⟩ := (h.cells i).1
  refine ⟨P,R,pr,?_⟩
  rintro Q ⟨j,c,hq⟩
  revert Q
  induction c with
  | refl => exact plane
  | @tail j _ _ e ih =>
    intro Q hq
    obtain ⟨X,hx,Y,hy,Z,hz,a,b,rfl⟩ := Patch.span e.2 (h.cells j).2.1 hq
    exact Patch.mix_plane (Patch.mix_plane (ih X hx) (ih Y hy) a)
      (Patch.mix_plane (ih X hx) (ih Z hz) b) _

theorem patch_rigid (h : Valid f) (k : Extra (f:=f) M) (c : Relation.ReflTransGen (seam f) i j)
    (t : ℝ) (ht : t ∈ Corner.Time) (P : Point) (hp : P ∈ polygon (solid f) i)
    (Q : Point) (hq : Q ∈ polygon (solid f) j) :
    sqDist (M.send i P t) (M.send j Q t) = sqDist P Q := by
  revert Q
  induction c with
  | refl => exact fun Q hq => M.rigid i P hp Q hq t ht
  | @tail j l _ e ih =>
    intro Q hq
    let g := fun X => M.send j X t
    have rig : IsRigid (polygon (solid f) j) g := fun X hx Y hy => M.rigid j X hx Y hy t ht
    apply Patch.extend e.2 (h.cells j).2.1 rig ih _ hq
    intro X hx
    rw [Corner.symmetry,Corner.symmetry Q X]
    exact (k t ht).1 j l e X hx Q hq

theorem patch_agree (h : Valid f) (k : Extra (f:=f) M) (c : Relation.ReflTransGen (seam f) i j)
    (t : ℝ) (ht : t ∈ Corner.Time) (P : Point) (hp : P ∈ polygon (solid f) i)
    (hq : P ∈ polygon (solid f) j) : M.send i P t = M.send j P t := by
  apply FiniteDrawing.equal
  rw [patch_rigid h k c t ht P hp P hq]
  simp [sqDist]

end Welded
end
