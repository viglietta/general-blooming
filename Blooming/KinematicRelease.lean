import KinematicConvex
import KinematicBridge

noncomputable section
namespace SaddleKin
namespace Side

variable {n T M E K L δ : ℝ} (d : Side) (s : Scale n T M E K L δ)
  {i j : ℕ} {p u : V} {r : ℝ}

theorem panel_depth (hp : d.Panel s i p) :
    0 ≤ Q M K p ∧ Q M K p ≤ 3*M/2 := by
  obtain ⟨c,t,x,hc,hc',_,hx,rfl⟩ := hp
  have hq : 0 ≤ Q M K x := by linarith [(abs_le.mp hx.2.2).1,s.err,s.small]
  have hq' : Q M K x ≤ 3*M/2 := by linarith [(abs_le.mp hx.2.2).2,s.small]
  rw [interpolate_Q x _ c (d.hinge_q s i t)]
  exact ⟨mul_nonneg hc hq, (mul_le_of_le_one_left hq hc').trans hq'⟩

theorem ratio_nonneg (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hr : 0 ≤ r) (hf : r ≤ d.flat s i) :
    0 ≤ ratio (d.Dvec s i) (d.tiltRate s i) r := by
  have e := lt_of_lt_of_le one_pos (d.norm_axis s hi hin).1
  rcases hf.eq_or_lt with h | h
  · subst r
    exact (ends_flat e _).ge
  exact (stays_above e (((flat_signs e _).1).trans_le hr) h).le

theorem opening_bounds (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hp : d.Panel s i p)
    (hr : 0 ≤ r) (hf : r ≤ d.flat s i) :
    let a := Q M K p / D (L*i) K * U (d.Dvec s i) r
    let b := Q M K p / D (L*i) K * B (d.Dvec s i) r
    0 ≤ a ∧ a ≤ 2*M ∧ 0 ≤ b ∧ b ≤ 2*M := by
  have ⟨hq,hq'⟩ := d.panel_depth s hp
  have dm := d.plate s hi hin
  have hm : 0 < M := by linarith [s.big,s.deep]
  have hq₀ := div_nonneg hq dm.dpos.le
  have hq₁ : Q M K p / D (L*i) K ≤ 8*M/5 := by
    rw [div_le_iff₀ dm.dpos]
    linarith [mul_le_mul_of_nonneg_left dm.denom.1 hm.le]
  have hu : 0 ≤ U (d.Dvec s i) r := div_nonneg (by positivity) (chart_pos _ _).le
  have hb : 0 ≤ B (d.Dvec s i) r := div_nonneg (by positivity) (chart_pos _ _).le
  have ha := (d.norm_axis s hi hin).1
  have h₁ := (abs_le.mp (motion_bounds ha r).1).2
  have h₂ := (abs_le.mp (d.rate_bound s hi hin)).2
  have h₃ := d.ratio_nonneg s hi hin hr hf
  unfold ratio C at h₃
  have h₄ : B (d.Dvec s i) r ≤ 5/4 := by
    linarith [mul_le_mul h₂ h₁ hu (show 0 ≤ 2*K by linarith [s.kpos]),
      mul_le_mul_of_nonneg_right ha hb,s.tiny]
  refine ⟨mul_nonneg hq₀ hu,?_,mul_nonneg hq₀ hb,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₁ hq₀]
  · linarith [mul_le_mul_of_nonneg_left h₄ hq₀]

theorem right_release (hi : 1 ≤ i) (hin : (i:ℝ) ≤ n) (hj : 1 ≤ j) (hjn : (j:ℝ) ≤ n)
    (hp : left.Panel s i p) (hu : right.Panel s j u)
    (hr : 0 ≤ r) (hf : r ≤ right.flat s j) :
    left.rotate s i (left.flat s i) p ≠ right.rotate s j r u := by
  have ⟨e,a⟩ := left.flat_location s hi hin hp
  intro bad
  rw [bad] at e a
  change (right.rotate s j r u).y < (right.rotate s j r u).x at a
  rcases hf.eq_or_lt with eq | lt
  · subst r
    exact (lt_asymm a (right.flat_location s hj hjn hu).2)
  have h := lt_of_lt_of_le one_pos (right.norm_axis s hj hjn).1
  rcases right.root_clear s hj hjn hu (((flat_signs h _).1).trans_le hr) lt with g | ⟨w,hw,g⟩
  · exact (ne_of_gt g) e
  · rw [g] at a
    have x := (right.hinge_range s hj hjn hw).1
    have hA := right.plate s hj hjn
    have hy : w < 0 := by linarith [s.big,s.tall]
    have hI : 0 < (right.mount s).I j :=
      (intercept_bound s (show 1 ≤ (j:ℝ) by exact_mod_cast hj) hjn (right.base_bound s)).1
    change (right.mount s).F j w < w at a
    unfold Chain.F line at a
    linarith [mul_le_mul_of_nonpos_right (show (right.mount s).A j ≤ 1 by
      linarith [hA.A₁,s.tiny]) hy.le]

end Side

namespace Bridge
open SaddleMount

variable {ρ : ℝ} (I J : Band) (tested : Bool) (S : Pair.Small ρ)

include S in
theorem from_five {r : ℝ} (hr : chart (1/ρ^3) (ρ^24) 5 ≤ r) : 0 ≤ r := by
  rw [chart_eq S] at hr
  have := S.pos
  exact (show 0 ≤ ρ^27*5/2 by positivity).trans hr

theorem left_release {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hk' : (k:ℝ) ≤ 1/ρ) (hl' : (l:ℝ) ≤ 1/ρ)
    (park : J.hi ≤ 4) (y z u w r : ℝ)
    (hr : 0 ≤ r) (hf : r ≤ Side.left.flat (scale S) k) :
    let p := mountedPair I J tested S k l
    let P : V := ⟨p.x y z,y,z⟩
    let R : V := ⟨u,p.v u w,w⟩
    Side.left.Panel (scale S) k P → Side.right.Panel (scale S) l R →
    p.Extents ρ y z u w →
    let a := Side.left.rotate (scale S) k r P
    let b := Side.right.rotate (scale S) l (chart (1/ρ^3) (ρ^24) 5) R
    ¬ (|a.x-b.x| ≤ ρ^47 ∧ |a.y-b.y| ≤ ρ^47 ∧ |a.z-b.z| ≤ ρ^47) := by
  intro p P R hp hu E
  have ⟨a,b⟩ := slopes_ok S Side.left hk hk'
  have ⟨c,d⟩ := slopes_ok S Side.right hl hl'
  have ⟨g,_,ng⟩ := Pair.mounted S ((abs_of_nonneg (Nat.cast_nonneg k)).le.trans hk')
    ((abs_of_nonneg (Nat.cast_nonneg l)).le.trans hl') a b c d I J tested
  have ⟨q1,q2⟩ := Side.right.panel_depth (scale S) hu
  have hpos := S.pos
  have hM : 0 < 1/ρ^3 := by positivity
  have q2' : p.depthR ρ u w ≤ 2/ρ^3 := by
    change p.depthR ρ u w ≤ 3*(1/ρ^3)/2 at q2
    rw [show 2/ρ^3 = 2*(1/ρ^3) by ring]
    linarith
  have ⟨a₀,a₁,b₀,b₁⟩ := Side.left.opening_bounds (scale S) hk hk' hp hr hf
  have h := g.release_clear E q1 q2' ng park
    ((abs_of_nonneg a₀).le.trans (a₁.trans (by exact le_of_eq (by ring) : 2*(1/ρ^3) ≤ 2/ρ^3)))
    (by linarith [pow_pos hpos 24]) b₀ (b₁.trans (le_of_eq (by ring)))
  let A := (Side.left.mount (scale S)).A k
  let B' := (Side.right.mount (scale S)).A l
  have h₀ := (Side.left.plate (scale S) hk hk').dpos.ne'
  have hP : leftPlane k (2*ρ^20*k) (ρ^10) A P := rfl
  have moving :
      Side.left.rotate (scale S) k r P =
      (p.leftMove y z
        (Q (1/ρ^3) (ρ^10) P / D p.k (ρ^10) * U (leftD (ρ^10) A) r)
        (Q (1/ρ^3) (ρ^10) P / D p.k (ρ^10) * B (leftD (ρ^10) A) r)).spatial := by
    refine (left_turn h₀ hP (1/ρ^3) (center (1/ρ) (1/ρ^40) k) r).trans ?_
    ext <;> simp only [displaced,add,sm,leftN,Pair.leftMove,Vector.spatial,
      p,P,mountedPair,Pair.mount,A,Pair.slope,alpha,D,Pair.axisL,Pair.normalL,
      Vector.cross,cross,leftD] <;> ring
  have parked : Side.right.rotate (scale S) l (chart (1/ρ^3) (ρ^24) 5) R =
      (p.Rgt (p.chart ρ 0 (Pair.axisR ρ B').sq 0 5) u w).spatial :=
    (recenterR I J tested S hl hl' k 5 u w).trans
      (Pair.rightTurn_eq g (B := B') rfl rfl 0 0 5 u w)
  dsimp only
  rw [moving,parked]
  exact fun bad => h ⟨bad.1,bad.2.1,bad.2.2⟩

end Bridge
end SaddleKin

#print axioms SaddleKin.Side.opening_bounds
#print axioms SaddleKin.Side.right_release
#print axioms SaddleKin.Bridge.left_release
