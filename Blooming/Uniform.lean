import Diagonal
import ShellGlue

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def close (r : ℝ) (a b : SaddleKin.V) :=
  |a.x-b.x| ≤ r^47 ∧ |a.y-b.y| ≤ r^47 ∧ |a.z-b.z| ≤ r^47

theorem close.symm {r : ℝ} {a b : SaddleKin.V} (h : close r a b) : close r b a := by
  unfold close
  rw [abs_sub_comm b.x,abs_sub_comm b.y,abs_sub_comm b.z]
  exact h

theorem close.read {r : ℝ} {a b : SaddleKin.V} (h : close r a b) (d : Side) :
    |d.X a - d.X b| ≤ r^47 ∧ |d.Y a - d.Y b| ≤ r^47 := by
  cases d
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩

theorem scale_limits {r : ℝ} (S : SaddleMount.Pair.Small r) :
    5*(1/r)*(1/r^3) ≤ 3*r^6*(1/r^40) ∧ r^47 ≤ 1 ∧
    2*r^47 ≤ 1/(20*(1/r)) ∧ 100*(1/r) ≤ 1/r^3 ∧ 100*(1/r) ≤ 1/r^40 := by
  have h := S.pos
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp
  · linarith [S.drop 30 0]
  · linarith [S.drop 47 0]
  · linarith [S.drop 46 0]
  · linarith [S.drop 2 0]
  · linarith [S.drop 39 0]

theorem OrderOK.far {x : Pin E V → ℝ} (h : OrderOK x)
    {G : Network E V} {j₀ : V} {i j : Pin E V} {y z u w : ℝ}
    (hi : (y,z) ∈ onLeaf G j₀ i) (hj : (u,w) ∈ onLeaf G j₀ j)
    (he : side i = side j) (hlt : ix j < ix i) :
    ¬ close (rho E V) (moved (asSpin x) i y z) (moved (asSpin x) j u w) := by
  have hp := as_panel hi
  have hq := as_panel hj
  rw [← he] at hq
  rw [placement,placement,← he]
  intro near
  have ⟨a,b,c,_⟩ := scale_limits (tiny E V)
  have gap := (side i).transverse_gap (sc E V) (range j).1 hlt (range i).2 hp hq
    (h.range' i).1 (h.order i j he hlt) a b c (near.read (side i)).2
  exact gap.not_ge (abs_le.mp (near.read (side i)).1).2

def opposite (G : Network E V) (j₀ : V) (b : Angles E V) :=
  ∀ l k y z u w, (y,z) ∈ onLeaf G j₀ (.inl l) → (u,w) ∈ onLeaf G j₀ (.inr k) →
    ¬close (rho E V) (moved b (.inl l) y z) (moved b (.inr k) u w)

theorem final_gap (G : Network E V) (j₀ : V) (t : ℝ) :
    opposite G j₀ (asSpin (sweep t)) := by
  intro l k y z u w hl hr
  rw [placement,placement]
  have al := as_panel hl
  have ar := as_panel hr
  have ⟨il,lim⟩ := range (V := V) (.inl l)
  have ⟨ik,kim⟩ := range (E := E) (.inr k)
  have ⟨l₀,l₁⟩ := limits t (V := V) (.inl l)
  have ⟨k₀,k₁⟩ := limits t (E := E) (.inr k)
  rcases once t (rank_diff l k) with done | park
  · have ⟨_,small,_,big,tall⟩ := scale_limits (tiny E V)
    have a := (Side.left.diagonal (sc E V) il lim al big tall l₀).2 done
    have b := (Side.right.diagonal (sc E V) ik kim ar big tall k₀).1
    intro bad
    have n := nlarge (sc E V)
    have e := abs_le.mp bad.1
    have f := abs_le.mp bad.2.1
    simp only [side,Side.X,Side.Y] at a b e f
    linarith only [a,b,e,f,n,small]
  · rw [park]
    have ext := (SaddleMount.plate_extent (rig E V) G j₀ l k hl hr).1
    exact Bridge.left_release (fstBand (G.rect j₀ l k)) (sndBand (G.rect j₀ l k))
      (G.rect j₀ l k).isSome (tiny E V) il ik lim kim (rect_bands G j₀ l k).2.2
      y z u w _ l₀ l₁ al ar ext

end
end FreeNet
