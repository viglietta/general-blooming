import SolverSampleClipSpine

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck

variable {θ : ℝ} {X Y : V} {f g : Face} {w : |δ| ≤ 3}
    {l : A I → Clip.Interval} {u : B I → Clip.Interval}
    {M : RowMesh S T w l} {N : ColMesh S T w u}

structure BookCut {U W : Type} (a b : V) (l : U → Clip.Interval) (u : W → Clip.Interval)
    (L R : Set Face) where
  spine : Clip.Interval
  first : 0 < spine.l
  last : spine.u < 1
  rows : ∀ i, (l i).u < 1
  cols : ∀ i, 0 < (u i).l
  left : ∀ f ∈ L, Bevel.cut spine (vertices f) a b
  right : ∀ g ∈ R, Bevel.cut spine (vertices g) a b

abbrev Trims (M : RowMesh S T w l) (N : ColMesh S T w u) :=
  BookCut (footL I S) (footR I T) l u M.triangles N.triangles

theorem Passage.trimmed (H : Passage S T w v θ) (t : Trims M N)
    (p : TrimLeft M v f P X) (q : TrimRight N v g Q Y)
    (eq : (swing (footL I S) (footR I T) θ).move X = Y) : Shared f g P Q := by
  have k := hinge_line S T
  have a := left_set S T (show leftPins S T ⊆ leftPins S T from Set.Subset.rfl)
  have b := right_set S T (show rightPins S T ⊆ rightPins S T from Set.Subset.rfl)
  have lm : ∀ f ∈ M.triangles, Bevel.Mask (vertices f) (footL I S) (footR I T) r :=
    fun f e => Bevel.mask (fun z hz => left_axis k a (p:=SaddleKin.point z) hz) (M.stays f e)
  have rm : ∀ g ∈ N.triangles, Bevel.Mask (vertices g) (footL I S) (footR I T) r :=
    fun g e => Bevel.mask (fun z hz => right_axis k b (q:=SaddleKin.point z) hz) (N.stays g e)
  rcases p with ⟨e,m,rfl⟩|⟨i,j,rfl,c,rfl⟩ <;>
    rcases q with ⟨e',m',rfl⟩|⟨i',j',rfl,c',rfl⟩
  · exact Bevel.contact t.spine k H.start H.stop (t.left f e) (t.right g e')
      (lm f e) (rm g e') m m' eq

  · have u := colOld S T w i' c'.contains
    have y : Narrow θ ∨ Front.depth r (rightAt T i' (v (.inr i')) Q) = 0 := by
      rcases H.phase with s|s
      · exact .inl s
      rw [s]
      exact .inr (col_plane S T w i' u)
    obtain ⟨z,_,_⟩ := col_touch k H.start H.stop (col_cone S T w i' u (v (.inr i'))) a
      (convexHull_min (M.stays f e) (convex_convexHull ℝ _) m) y eq
    rw [z] at m
    have o := (Bevel.lift t.spine (t.left f e) (lm f e) m).2.2
      (by simp [projected,SaddleKin.cross,SaddleKin.sub,mul_comm])
    have j := Bevel.openX t.spine k t.first t.last (convexHull_mono Set.inter_subset_right o)
    exact (lt_irrefl _ j.1).elim
  · have u := rowOld S T w i c.contains
    have y : Narrow θ ∨ Front.depth r (leftAt S i (v (.inl i)) P) = 0 := by
      rcases H.phase with s|s
      · exact .inl s
      rw [s]
      exact .inr (row_plane S T w i u)
    obtain ⟨_,z,_⟩ := row_touch k H.start H.stop (row_cone S T w i u (v (.inl i))) b
      (convexHull_min (N.stays g e') (convex_convexHull ℝ _) m') y eq
    rw [z] at m'
    have o := (Bevel.lift t.spine (t.right g e') (rm g e') m').2.2
      (by simp [projected,SaddleKin.cross,SaddleKin.sub])
    have j := Bevel.openX t.spine k t.first t.last (convexHull_mono Set.inter_subset_right o)
    exact (lt_irrefl _ j.2).elim
  exact (H.separate i i' _ _ (rowOld S T w i c.contains) (colOld S T w i' c'.contains) eq).elim

#print axioms Passage.trimmed
end TriangleTree.Book.Clear
