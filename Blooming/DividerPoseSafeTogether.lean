import DividerPoseSafeOpen
import DividerPoseSafePitch
import DividerRelease

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

variable (Z : Scheme I) (S : Twelve.Scale I r D₀) {v : Blade I → ℝ}

theorem path (yes : I.canReverse) :
    JoinedIn {q | Stage Z S q} (dial r (home I)) (finish Z S) :=
  (chart_path Z S yes).trans ((release_path Z S).mono (fun _ h => .inr h))

theorem small_dial (pr : Pair.Small r) {p : Signals I}
    (hp : p ∈ clear (padded I) (selector I) (marked I)) (b : Blade I) :
    2*|dial r p b| ≤ r^10 := by
  have e {x : ℝ} (h : |x| ≤ 5) : 2*|r^27*x/2| ≤ r^10 := by
    rw [← Bridge.chart_eq pr]
    exact Side.chart_bound (Bridge.scale pr) h
  rcases b with l|k
  · exact e (pair_bounds hp.1.1 hp.1.2.1 hp.1.2.2 l .g).1
  · exact e (pair_bounds hp.1.1 hp.1.2.1 hp.1.2.2 .s k).2

theorem small_five (pr : Pair.Small r) : 2*|five r| ≤ r^10 := by
  rw [five,← Bridge.chart_eq pr]
  exact Side.chart_bound (Bridge.scale pr) (by norm_num)

theorem stage_lo (stage : Stage Z S v) (b : Blade I) : -(r^10) ≤ 2*v b := by
  rcases stage with ⟨p,h,rfl⟩|rel
  · linarith only [small_dial S.left.toSmall h b,neg_le_abs (dial r p b)]
  have pr := S.left.pos
  linarith only [(rel.span b).1,show 0 ≤ five r by unfold five; positivity,pow_pos pr 10]

variable {a b : SaddlePolygon.Point}
theorem row_pair (stage : Stage Z S v) {i j : Row I} (h : Z.rowNum j < Z.rowNum i)
    (hi : a ∈ blade Z S (.inl i)) (hj : b ∈ blade Z S (.inl j)) :
    put Z S v (.inl i) a ≠ put Z S v (.inl j) b := by
  have f : Z.rowNum j-1 < Z.rowNum i-1 := by
    have : 1 ≤ Z.rowNum j := place_pos _ _
    omega
  have o : 2*|v (.inl j)| ≤ r^10 ∨ v (.inl i) = finish Z S (.inl i) := by
    rcases stage with ⟨p,e,rfl⟩|rel
    · exact .inl (small_dial S.left.toSmall e _)
    rcases rel.left i j h with eq | eq
    · exact .inl (by rw [eq]; exact small_five S.left.toSmall)
    exact .inr eq
  intro bad
  have e := separate f (mountedL Z S i) (mountedL Z S j) (pitch_both S).1
    (soundL Z S i) (soundL Z S j) (panelL Z S i hi) (panelL Z S j hj)
    (stage_lo Z S stage (.inl i)) o (congrArg V.y bad)
  change r/4 < (put Z S v (.inl i) a).x - (put Z S v (.inl j) b).x at e
  rw [bad,sub_self] at e
  linarith only [e,S.left.pos]

theorem col_pair (stage : Stage Z S v) {i j : Col I} (h : Z.colNum j < Z.colNum i)
    (hi : a ∈ blade Z S (.inr i)) (hj : b ∈ blade Z S (.inr j)) :
    put Z S v (.inr i) a ≠ put Z S v (.inr j) b := by
  have f : Z.colNum j-1 < Z.colNum i-1 := by
    have : 1 ≤ Z.colNum j := place_pos _ _
    omega
  have o : 2*|v (.inr j)| ≤ r^10 ∨ v (.inr i) = finish Z S (.inr i) := by
    rcases stage with ⟨p,e,rfl⟩|rel
    · exact .inl (small_dial S.left.toSmall e _)
    rcases rel.right i j h with eq | eq
    · exact .inl (by rw [eq]; exact small_five S.left.toSmall)
    exact .inr eq
  intro bad
  have e := separate f (mountedR Z S i) (mountedR Z S j) (pitch_both S).2
    (soundR Z S i) (soundR Z S j) (panelR Z S i hi) (panelR Z S j hj)
    (stage_lo Z S stage (.inr i)) o (congrArg V.x bad)
  change r/4 < (put Z S v (.inr i) a).y - (put Z S v (.inr j) b).y at e
  rw [bad,sub_self] at e
  linarith only [e,S.left.pos]

theorem disjoint (stage : Stage Z S v) {i j : Blade I} (ne : i ≠ j)
    (hi : a ∈ blade Z S i) (hj : b ∈ blade Z S j) :
    put Z S v i a ≠ put Z S v j b := by
  rcases i with i|i <;> rcases j with j|j
  · rcases lt_or_gt_of_ne (Z.row_inj.ne (show i ≠ j by simpa using ne)) with h|h
    · exact (row_pair Z S stage (place_lt h) hj hi).symm
    exact row_pair Z S stage (place_lt h) hi hj
  · exact opposite Z S stage hi hj
  · exact (opposite Z S stage hj hi).symm
  · rcases lt_or_gt_of_ne (Z.col_inj.ne (show i ≠ j by simpa using ne)) with h|h
    · exact (col_pair Z S stage (place_lt h) hj hi).symm
    exact col_pair Z S stage (place_lt h) hi hj

#print axioms disjoint
#print axioms path
end FreeNet.Distributed.Twelve.Front
