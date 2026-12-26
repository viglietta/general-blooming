import Circles

namespace FreeNet.Layout
noncomputable section
open SaddleKin
variable {E V : Type} (d : Layout E V)

theorem plateL (l : L E) :
    Plate (d.r^10) (2*d.r^20*d.row l) (d.A l) := by
  have p := d.small.pos
  have row := d.rows l
  have im := d.im
  have hk := (d.small.index (i := d.row l)
    (by rw [abs_of_pos (by linarith)]; linarith)).1
  have h0 : 0 < d.row l := by linarith
  exact ⟨by positivity,by linarith [d.small.drop 10 0],by positivity,
    by linarith [(abs_le.mp hk).2,d.small.drop 19 10,pow_pos p 10], (d.ha l).1,
    by linarith [(d.ha l).2,d.small.drop 39 10,pow_pos p 10]⟩

theorem ratio_pos {a : State E V} (hi : Interior a) (l : L E) :
    0 < ratio (d.dir (.inl l))
      (slope (2*d.r^20*d.row l) (d.r^10) (d.A l)) (d.q * readL a l) := by
  let x := d.q * readL a l
  let k := slope (2*d.r^20*d.row l) (d.r^10) (d.A l)
  let v := d.dir (.inl l)
  have hk : |k| ≤ 1 := (d.plateL l).cBound.trans (by linarith [(d.plateL l).small])
  have h := hi.closed
  have hb := (pair_bounds h.1 h.2.1 h.2.2 l .g).1
  have hx : |x| ≤ 1/10 := by
    unfold x
    rw [abs_mul,abs_of_pos d.qpos]
    nlinarith [d.qpos,d.qsmall]
  have h1 : sq v * x^2 ≤ 3*(1/10)^2 :=
    mul_le_mul (d.axis_bound _) (by nlinarith [abs_le.mp hx]) (sq_nonneg _) (by norm_num)
  have h2 : |k*x| ≤ 1*(1/10) := by rw [abs_mul]; gcongr
  change 0 < ratio v k x
  unfold ratio C U SaddleKin.B
  have hp := chart_pos v x
  field_simp
  linarith [(abs_le.mp h2).1]

theorem off_plane {b : Angles E V} (h : d.circle b) (hi : d.inner b) (l : L E) :
    0 < Q (1/d.r^3) (d.r^10) (d.rotL b l 0 0) := by
  let a := d.decodeA b
  have same : d.angles a = b := d.chart_cancel h (fun i => (hi.1 i).le)
  rw [← same]
  have hp : leftPlane (d.row l) (2*d.r^20*d.row l) (d.r^10) (d.A l) (d.ptL l 0 0) := rfl
  have p := height_left (d.plateL l).dpos.ne' hp (1/d.r^3) 0 (d.q*readL a l)
  refine lt_of_lt_of_eq ?_ p.symm
  refine mul_pos ?_ (d.ratio_pos hi.2 l)
  have hr := d.small.pos
  have hi' : 0 < d.row l := by linarith [(d.rows l).1]
  simp only [Q, ptL, mul_zero, add_zero, sub_zero]
  positivity

theorem flat_necessary [Fintype E] [Fintype V] (G : Network E V) (j₀ : V)
    {a : E → Bool} (ha : G.legal a) (hs : ∀ j, (G.gate j).simple)
    {b : Angles E V} {l : L E}
    (flat : ∀ y z, Q (1/d.r^3) (d.r^10) (d.rotL b l y z) = 0)
    (path : JoinedIn (d.openCores G j₀) (d.angles (G.start a)) b) :
    Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  apply d.outside G j₀ ha hs _ path
  intro hi
  exact (d.off_plane path.target_mem.1 hi l).ne' (flat 0 0)

#print axioms FreeNet.Layout.flat_necessary
end
end FreeNet.Layout
