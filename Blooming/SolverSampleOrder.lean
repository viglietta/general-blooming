import SolverSampleContact

noncomputable section
namespace TriangleTree.FanSample.Junction
open FreeNet.Distributed.Twelve
open Book.Attach Crossing
set_option maxHeartbeats 460000

variable {n i j : ℕ} {r t p q x z f g a b : ℝ} {C : Balance.Chain n}

theorem speed_lower (C : Balance.Chain n) (h : i ≤ n) : 1/2 ≤ C.speed i := by
  have u : 1/2 ≤ C.speed n := by norm_num [Balance.Chain.speed,C.sum]
  rcases h.eq_or_lt with e|e
  · rwa [e]
  exact u.trans (C.decreasing e le_rfl).le

theorem pitch {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n)
    {s : ℝ} (v : s*s = 1) (h : j+1 < n) :
    let D := G.track S v
    1/4 ≤ D.slope (j+1) - D.slope j := by
  intro D
  have l : 1/2 ≤ D.line (j+1) - D.line j := by
    have a := (abs_le.mp (S.aim v h)).1
    have b := (abs_le.mp (S.aim v (by omega : j < n))).2
    rw [Nat.cast_add,Nat.cast_one] at a
    change 1/2 ≤ interceptAt r s (j+1) - interceptAt r s j
    linarith only [a,b]
  rw [D.step,show (1:ℝ)/4 = 1/2 * (1/2) by norm_num]
  exact mul_le_mul l (speed_lower D h.le) (by norm_num) (by linarith only [l])

theorem gap (l : j < i) (h : i < n) (a : t ≤ C.time (j+1))
    (w : 1/4 ≤ C.slope (j+1) - C.slope j) :
    (C.time (j+1)-t)/4 ≤ C.atTime i t - C.atTime j t := by
  have m := C.compare_next (by omega : j+1 < n) t
  have d : C.atTime (j+1) t ≤ C.atTime i t := by
    rcases (show j+1 ≤ i from l).eq_or_lt with e|e
    · rw [e]
    exact (C.later e h (a.trans_lt
      (C.increasing (Nat.lt_succ_self (j+1)) (by omega)))).le
  linarith only [m,d,mul_le_mul_of_nonneg_right w (sub_nonneg.mpr a)]

structure Trace (C : Balance.Chain n) (i : ℕ) (r t x z p f a : ℝ) : Prop where
  sample : Slice (r^8) (C.time i) (C.time (i+1)) t p
  offset : r^3*(x - C.atTime i t) = p*f
  depth : z = p*a

theorem unique (s : SaddleMount.Pair.Small r) (l : j < i) (h : i < n)
    (w : 1/4 ≤ C.slope (j+1)-C.slope j) (u : Schedule (r^8) f g a b)
    (P : Trace C i r t x z p f a) (Q : Trace C j r t x z q g b) :
    i = j+1 ∧ t = C.time i ∧ x = C.place i ∧ z = 0 := by
  have e := (times C (i:=j+1) (by omega)).1
  have k : C.time (j+1) ≤ C.time i := by
    rcases (show j+1 ≤ i from l).eq_or_lt with d|d
    · rw [d]
    exact (C.increasing d h.le).le
  have m : r^8 ≤ 1/2 := by linarith only [s.drop 8 0]
  have pr := pow_pos s.pos 3
  have v := gap l h (sub_nonneg.mp (Q.sample.near e m).1) w
  have c : 700*r^8 < r^3/4 := by linarith only [pr,s.drop 8 3]
  have r₀ := mul_le_mul_of_nonneg_left v pr.le
  obtain ⟨d,o,zp,_⟩ := joint P.sample Q.sample k e (pow_pos s.pos 8).le m c u
    (P.depth.symm.trans Q.depth) (by linarith only [P.offset,Q.offset,r₀])
  have y := d.trans o.symm
  refine ⟨?_,y,?_,by rw [P.depth,zp,zero_mul]⟩
  · exact le_antisymm (le_of_not_gt fun gt => (C.increasing gt h.le).ne o.symm) l
  have b₀ := P.offset
  rw [zp,zero_mul,y,C.touches h.le] at b₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp b₀).resolve_left pr.ne')

#print axioms pitch
#print axioms unique
end TriangleTree.FanSample.Junction
