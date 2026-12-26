import SolverSampleYard

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach
variable {r : ℝ} {m n i u N : ℕ} {P R : V}
    {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n) (T : Space r N)
    (d : Side) (h : i < n) (L : FanSample.Strip u) (ok : ∀ j, Fits (L.profile j))
    (cap : ∀ j, L.station j < N) (len : m+1 = 2*u)

namespace Junction

def onEdge (C : Balance.Chain n) (d : Side) (r : ℝ) (i : ℕ) (P : V) :=
  ∃ t, C.time i ≤ t ∧ t ≤ C.time (i+1) ∧
    P = hinge d r (C.line i) (value C r i) (travel r t)

include h
theorem center_or_positive (p : Surface (track G S d) d r i P) :
    onEdge (track G S d) d r i P ∨ 0 < level r P := by
  obtain ⟨v,t,R,l,b,f,g,u,w,k⟩ := p.split
  rcases b.eq_or_lt with e|e
  · left
    refine ⟨t,f,g,?_⟩
    rw [k,e]
    ext <;> simp [add,sm]
  right
  have a := (core_limits G S d h u w 0).2
  have z : 0 < level r R := by linarith only [(abs_le.mp a).1,S.drop 8 0]
  have j := interpolate_Q R _ (1-v) (Front.hinge_q d (rail G S d h) (travel r t))
  rw [sub_sub_cancel] at j
  have depth : 0 < Front.depth r R := pos_of_mul_pos_right z (pow_pos S.pos 3).le
  rw [k,level]
  exact mul_pos (pow_pos S.pos 3) ((mul_pos (sub_pos.mpr e) depth).trans_eq j.symm)

theorem roll_clear (p : Surface (track G S d) d r i P) {x : ℝ}
    (s : -(r^10) ≤ 2*x) (e : x < flat d r i (value (track G S d) r i)) :
    onEdge (track G S d) d r i P ∨ 0 < Front.depth r (image G S d i x P) := by
  rcases center_or_positive G S d h p with z|z
  · exact .inl z
  right
  have w := (trace G S d h p x).depth
  have a := valid G S d h
  have k := stays_above (one_pos.trans_le a.norm.1) (above a s) e
  exact pos_of_mul_pos_right ((mul_pos z k).trans_eq w.symm) (pow_pos S.pos 3).le

theorem flat_clear (p : Surface (track G S d) d r i P)
    (e : let C := track G S d
         let W := image G S d i (flat d r i (value C r i)) P
         d.X W ≤ C.atTime i (countAt d r W)) : onEdge (track G S d) d r i P := by
  rcases center_or_positive G S d h p with z|z
  · exact z
  have a := valid G S d h
  have w := (trace G S d h p (Front.flat d (rail G S d h))).offset
  have k : 0 < Front.gap d (rail G S d h) (Front.flat d (rail G S d h)) :=
    (by norm_num : (0:ℝ)<1/2).trans_le a.flat_bound
  exact False.elim (((mul_pos z k).trans_eq w.symm).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (pow_pos S.pos 3).le (sub_nonpos.mpr e)))

omit h in
theorem fixed (p : onEdge (track G S d) d r i P) (x : ℝ) :
    image G S d i x P = P := by
  obtain ⟨t,_,_,e⟩ := p
  rw [e]
  exact roll_fixed _

theorem support (p : Surface (track G S d) d r i P) {x : ℝ}
    (s : -(r^10) ≤ 2*x) (e : x ≤ flat d r i (value (track G S d) r i))
    (z : Front.depth r (image G S d i x P) = 0)
    (y : d.X (image G S d i x P) ≤ (track G S d).atTime i (countAt d r (image G S d i x P))) :
    onEdge (track G S d) d r i P ∧ image G S d i x P = P := by
  have c : onEdge (track G S d) d r i P := by
    rcases e.eq_or_lt with c|c
    · rw [c] at y
      exact flat_clear G S d h p y
    exact (roll_clear G S d h p s c).resolve_right (not_lt.mpr z.le)
  exact ⟨c,fixed G S d c _⟩

#print axioms support
end Junction

end TriangleTree.FanSample
