import SolverBookBridgeCompare

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

def allowed (S t : ℝ) (P : Point) := P.2.1 = 0 ∨ Dock.back S t P ∨ Dock.sloping S t P
variable {P Q : Point}

def controlled (S t u : ℝ) (P Q : Point) :=
  min (sqDist P Q) (sqDist (Dock.last S t P 2) (Dock.last S t Q 2)) ≤
    2*sqDist (Dock.last S t P u) (Dock.last S t Q u)

theorem flip (b : controlled S t u Q P) : controlled S t u P Q := by
  have eq (x y : Point) : sqDist x y = sqDist y x := by unfold sqDist; ring
  rw [controlled,eq P Q,eq (Dock.last S t P 2),eq (Dock.last S t P u)]
  exact b

theorem stays (a : sqDist (Dock.last S t P u) (Dock.last S t Q u) = sqDist P Q) :
    controlled S t u P Q := by
  rw [controlled,a]
  apply min_le_of_left_le
  unfold sqDist
  linarith only [sq_nonneg (P.1-Q.1),sq_nonneg (P.2.1-Q.2.1),sq_nonneg (P.2.2-Q.2.2)]

theorem apart (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 2)
    (a : P.2.1 = 0) (b : Dock.back S t Q) : controlled S t u P Q := by
  have g := across h k v P.1 (sub_nonneg.mpr b.2)
  rw [controlled,Dock.fixed a,Dock.fixed a,Dock.rear k b.1,Dock.rear k b.1,
    (bridge_ends S t 0 _).2.1]
  simp only [sqDist,a,b.1]
  simp only [dist2,sub_sub_cancel] at g
  rcases le_total (dist2 (P.1,0) (Q.1,t)) ((P.1-(spanLen S t + (S-Q.1)))^2) with l|l
  · unfold dist2 at l
    rw [min_eq_left l] at g
    apply min_le_of_left_le
    linarith only [g,sq_nonneg (P.2.2-Q.2.2)]
  unfold dist2 at l
  rw [min_eq_right l] at g
  apply min_le_of_right_le
  linarith only [g,sq_nonneg (P.2.2-Q.2.2)]

theorem fixed_slope (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 2)
    (a : P.2.1 = 0) (b : Dock.sloping S t Q) : controlled S t u P Q := by
  obtain ⟨r,f,x,y⟩ := b
  have e : r ∈ UnitRange := ⟨f.1.le,f.2.le⟩
  by_cases j : u ≤ 1
  · apply stays
    rw [Dock.fixed a,Dock.strip k e x y,bridgePath,ite_eq_left j]
    simp only [sqDist,x,y]
  have g := descends h k (u:=u) ⟨le_of_not_ge j,v.2⟩ P.1
    (show 0 ≤ r*spanLen S t from mul_nonneg f.1.le (Real.sqrt_nonneg _))
  rw [controlled,Dock.fixed a,Dock.fixed a,Dock.strip k e x y,Dock.strip k e x y,
    (bridge_ends S t r 0).2.2.2,bridgePath,ite_eq_right j]
  apply min_le_of_right_le
  simp only [sqDist,a]
  simp only [dist2] at g
  linarith only [g,sq_nonneg (P.2.2-Q.2.2)]

theorem slope_rear (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 2)
    (a : Dock.sloping S t P) (b : Dock.back S t Q) : controlled S t u P Q := by
  obtain ⟨r,f,x,y⟩ := a
  have e : r ∈ UnitRange := ⟨f.1.le,f.2.le⟩
  rw [controlled,Dock.rear k b.1,Dock.rear k b.1,Dock.strip k e x y,Dock.strip k e x y]
  by_cases j : u ≤ 1
  · apply min_le_of_left_le
    rw [rearPath,ite_eq_left j,bridgePath,ite_eq_left j]
    have g := slope_back h k ⟨v.1,j⟩ (sub_nonneg.mpr b.2) f.2.le
    simp only [dist2,sub_sub_cancel] at g
    simp only [sqDist,x,y,b.1]
    linarith only [g,sq_nonneg (P.2.2-Q.2.2),sq_nonneg (r*S-Q.1),sq_nonneg (r*t-t)]
  apply min_le_of_right_le
  rw [(bridge_ends S t r _).2.1,(bridge_ends S t r 0).2.2.2,
    rearPath,ite_eq_right j,bridgePath,ite_eq_right j,land]
  have g := ray_dist 0 0 (γ S t u) (r*spanLen S t) (spanLen S t + (S-Q.1))
  unfold dist2 at g
  simp only [sqDist]
  rw [g]
  linarith only [sq_nonneg (P.2.2-Q.2.2),sq_nonneg (r*spanLen S t-(spanLen S t+(S-Q.1)))]

theorem compare (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 2)
    (a : allowed S t P) (b : allowed S t Q) : controlled S t u P Q := by
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact stays (by rw [Dock.fixed a,Dock.fixed b])
  · exact apart h k v a b
  · exact fixed_slope h k v a b
  · exact flip (apart h k v b a)
  · exact stays (Dock.rigid_rear h k a.1 b.1 u)
  · exact flip (slope_rear h k v b a)
  · exact flip (fixed_slope h k v b a)
  · exact slope_rear h k v a b
  obtain ⟨_,i,w,z⟩ := a
  obtain ⟨_,j,q,l⟩ := b
  exact stays (Dock.rigid_strip h k ⟨i.1.le,i.2.le⟩ ⟨j.1.le,j.2.le⟩ w z q l u)

#print axioms compare
end TriangleTree.Book.BridgeMotion
