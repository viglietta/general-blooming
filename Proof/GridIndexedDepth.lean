import GridIndexedMatch

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing (Hub)
open TriangleTree.Deform
namespace Short
open Clear.Order.Layout (level)
open SaddleKin (Side)

def localDepth {d : Side} {n : ℕ} : Tile d n → ℕ
  | .cap i _ _ => i-Clear.Order.Layout.upper d n
  | .wing _ => 0
  | .bar _ => 1
  | .lip _ => 2

def depth : Piece I → ℕ
  | .inl (.inl x) => x.2.val+2
  | .inl (.inr x) => x.2.val+2
  | .inr (.inl i) => localDepth i
  | .inr (.inr i) => localDepth i

theorem depth_bound (t : Piece I) : depth I t ≤ 17 := by
  rcases t with (⟨i,j⟩|⟨i,j⟩)|(i|j)
  · have := rowCount i
    simp only [depth]; omega
  · have := colCount i
    simp only [depth]; omega
  · cases i <;> simp [depth,localDepth,Clear.Order.Layout.upper]; omega
  cases j <;> simp [depth,localDepth,Clear.Order.Layout.upper]; omega

theorem level_depth {d : Side} {n : ℕ} (i : Fin n) : localDepth (level d i) = 0 := by
  unfold level
  split <;> simp [localDepth,Clear.Order.Layout.spine]

def Drops (i j : ℕ) := j ≤ i ∧ (i ≠ 0 → j < i)

theorem local_drops {d : Side} {n : ℕ} (a : 0 < n) {i j : Tile d n}
    (z : (Page.ordered d a).step i j) : Drops (localDepth i) (localDepth j) := by
  obtain ⟨h,rfl⟩ := z
  change Drops _ (localDepth (Page.parent a i))
  cases i with
  | cap i lo hi =>
    have y : Clear.Order.Layout.upper d n < i := lt_of_le_of_ne lo (fun t => h (by subst i; rfl))
    simp only [Page.parent,dite_eq_left y,localDepth,Drops]
    omega
  | wing j => rw [Page.parent,level_depth]; simp [Drops,localDepth]
  | bar j => rw [Page.parent,level_depth]; simp [Drops,localDepth]
  | lip _ => simp [Page.parent,Drops,localDepth]

theorem depth_drops (i j : Board I) (h : (front I).step i j) :
    Drops (depth I (parts I i)) (depth I (parts I j)) := by
  revert i j
  apply Rooted.on_join
  · apply Rooted.on_mount
    · exact fun _ _ h => local_drops (left_size I) h
    · intro i x y z
      have t : y.val < x.val := (Rooted.line _).lower z
      change Drops (x.val+2) (y.val+2)
      unfold Drops; omega
    exact fun i => show Drops 2 1 from by unfold Drops; omega
  · apply Rooted.on_mount
    · exact fun _ _ h => local_drops (right_size I) h
    · intro i x y z
      have t : y.val < x.val := (Rooted.line _).lower z
      change Drops (x.val+2) (y.val+2)
      unfold Drops; omega
    exact fun i => show Drops 2 1 from by unfold Drops; omega
  change Drops (localDepth (Clear.Order.Layout.spine .right _)) (localDepth (Clear.Order.Layout.spine .left _))
  simp [localDepth,Clear.Order.Layout.spine,Drops]

def prev (t : Piece I) := piece I ((half I).parent (tag I t))

theorem prev_tag (t : Piece I) :
    tag I (prev I t) = (half I).parent (tag I t) := (numbering I).left_inv _

theorem rank_drops (t : Piece I) (ne : tag I t ≠ (half I).root) :
    Drops (depth I t) (depth I (prev I t)) := by
  obtain ⟨a,rfl⟩ := (parts I).surjective t
  obtain ⟨j,e⟩ := (Cover.labels I).surjective ((half I).parent (tag I (parts I a)))
  have q : (front I).step a j := ((front I).renamed (Cover.labels I) a j).mp ⟨ne,e.symm⟩
  have v : prev I (parts I a) = parts I j := by
    apply (numbering I).symm.injective
    exact (prev_tag I _).trans e.symm
  rw [v]
  exact depth_drops I _ _ q

theorem local_step {t : Piece I} (h : depth I t ≠ 0) : localStep I t := by
  rcases t with _|(i|i)
  · trivial
  · intro e
    simp only [depth,show i = Clear.Order.Layout.spine .left _ from e,Clear.Order.Layout.spine,localDepth,Nat.sub_self] at h
    exact h rfl
  intro e
  simp only [depth,show i = Clear.Order.Layout.spine .right _ from e,Clear.Order.Layout.spine,localDepth,Nat.sub_self] at h
  exact h rfl

theorem drops {t : Piece I} (h : depth I t ≠ 0) :
    depth I (prev I t) < depth I t :=
  (rank_drops I t (fresh I t (local_step I h)).1).2 h

theorem ownership (p : Wall I) : depth I (owner I p) ≠ 0 := by
  rcases p with _|(((⟨i,j⟩|⟨i,j⟩)|(i|j))|((i|(_|(_|_)))|(j|(_|_))))
  all_goals simp [owner,part,portL,portR,Cover.blades,depth,localDepth,Page.endcap,Clear.Order.Layout.extra,Clear.Order.Layout.upper]
  all_goals try split_ifs <;> simp
  all_goals try omega

#print axioms depth_bound
#print axioms drops
#print axioms ownership
end Short
end TriangleTree.Book.Jacket.Repaired
end
