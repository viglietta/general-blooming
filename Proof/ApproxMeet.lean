import IntegerTrianglePair

noncomputable section
namespace SaddleMount.TrianglePair.Approx
open ExplicitNormal EffectivePlane Filter Topology

def crossR (x y : R) : R :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)

def triple (a b c : R) := inner a (crossR b c)

theorem lift_crossR (x y : V) : lift (cross x y) = crossR (lift x) (lift y) :=
  lift_cross x y

theorem triple_det (a b c : Plane) :
    triple (lift a.1) (lift b.1) (lift c.1) = (det a b c:ℝ) := by
  rw [triple,← lift_crossR,lift_dot,det]

theorem cross_limit {a b : ℕ → R} {x y : R}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => crossR (a i) (b i)) atTop (𝓝 (crossR x y)) :=
  ((ha.snd_nhds.fst_nhds.mul hb.snd_nhds.snd_nhds).sub (ha.snd_nhds.snd_nhds.mul hb.snd_nhds.fst_nhds)).prodMk_nhds
    (((ha.snd_nhds.snd_nhds.mul hb.fst_nhds).sub (ha.fst_nhds.mul hb.snd_nhds.snd_nhds)).prodMk_nhds
      ((ha.fst_nhds.mul hb.snd_nhds.fst_nhds).sub (ha.snd_nhds.fst_nhds.mul hb.fst_nhds)))

theorem inner_limit {a b : ℕ → R} {x y : R}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => inner (a i) (b i)) atTop (𝓝 (inner x y)) :=
  ((ha.fst_nhds.mul hb.fst_nhds).add (ha.snd_nhds.fst_nhds.mul hb.snd_nhds.fst_nhds)).add (ha.snd_nhds.snd_nhds.mul hb.snd_nhds.snd_nhds)

theorem triple_limit {a b c : ℕ → R} {x y z : R}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z)) :
    Tendsto (fun i => triple (a i) (b i) (c i)) atTop (𝓝 (triple x y z)) :=
  inner_limit ha (cross_limit hb hc)

theorem meet_formula (a b c : Plane) :
    lift (meet a b c) = (det a b c:ℝ)⁻¹ •
      ((a.2:ℝ) • crossR (lift b.1) (lift c.1) +
       (b.2:ℝ) • crossR (lift c.1) (lift a.1) +
       (c.2:ℝ) • crossR (lift a.1) (lift b.1)) := by
  rw [← lift_crossR,← lift_crossR,← lift_crossR]
  ext <;> simp [lift,meet,rhs,mul_add]

theorem solve {u v w : R} (h : triple u v w ≠ 0) (X : R) :
    (triple u v w)⁻¹ • (inner X u • crossR v w +
      inner X v • crossR w u + inner X w • crossR u v) = X := by
  have eq : inner X u • crossR v w + inner X v • crossR w u +
      inner X w • crossR u v = triple u v w • X := by
    ext <;> simp [triple,crossR,inner] <;> ring
  rw [eq,inv_smul_smul₀ h]

theorem meet_limit {t : ℕ → Triple} {u v w X : R}
    (ha : Tendsto (fun i => lift (t i).base.1) atTop (𝓝 u))
    (hb : Tendsto (fun i => lift (t i).left.1) atTop (𝓝 v))
    (hc : Tendsto (fun i => lift (t i).right.1) atTop (𝓝 w))
    (hA : Tendsto (fun i => ((t i).base.2:ℝ)) atTop (𝓝 (inner X u)))
    (hB : Tendsto (fun i => ((t i).left.2:ℝ)) atTop (𝓝 (inner X v)))
    (hC : Tendsto (fun i => ((t i).right.2:ℝ)) atTop (𝓝 (inner X w)))
    (h : triple u v w ≠ 0) :
    (∀ᶠ i in atTop, (t i).good) ∧ Tendsto (fun i => lift (t i).point) atTop (𝓝 X) := by
  have d := triple_limit ha hb hc
  simp only [triple_det] at d
  constructor
  · filter_upwards [d.eventually_ne h] with i hi
    intro e
    apply hi
    rw [show det (t i).base (t i).left (t i).right = 0 from e,Rat.cast_zero]
  · have r := (d.inv₀ h).smul (((hA.smul (cross_limit hb hc)).add
        (hB.smul (cross_limit hc ha))).add (hC.smul (cross_limit ha hb)))
    rw [solve h] at r
    simpa only [Triple.point,meet_formula] using r

theorem target_determinant (a b c d : R) :
    triple (crossR a b) (crossR a c) (crossR b d) = triple a b c * triple a b d := by
  unfold triple crossR inner
  ring

theorem triple_scale (a b c : R) (i j k : ℝ) :
    triple (i • a) (j • b) (k • c) = (i*j*k) * triple a b c := by
  simp [triple,crossR,inner]
  ring

theorem perpendicular (a b : R) (s : ℝ) :
    inner a (s • crossR a b) = 0 ∧ inner b (s • crossR a b) = 0 := by
  constructor <;> simp [inner,crossR] <;> ring

theorem scale_unit {x : R} (h : x ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ len (s • x) = 1 := by
  have p : 0 < len x := by
    by_contra! e
    apply h
    simp only [len,inner] at e
    have p := mul_self_nonneg x.1
    have q := mul_self_nonneg x.2.1
    have r := mul_self_nonneg x.2.2
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith
  have h' := Real.sqrt_pos.mpr p
  refine ⟨(Real.sqrt (len x))⁻¹,inv_ne_zero h'.ne',?_⟩
  rw [len_smul,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

theorem normals {a b c d : R} (h : triple a b c ≠ 0) (k : triple a b d ≠ 0) :
    ∃ u v w : R, len u = 1 ∧ len v = 1 ∧ len w = 1 ∧
      inner a u = 0 ∧ inner b u = 0 ∧ inner a v = 0 ∧ inner c v = 0 ∧
      inner b w = 0 ∧ inner d w = 0 ∧ triple u v w ≠ 0 := by
  have t : triple (crossR a b) (crossR a c) (crossR b d) ≠ 0 := by
    rw [target_determinant]
    exact mul_ne_zero h k
  have e : crossR a b ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,inner]
  have f : crossR a c ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,crossR,inner]
  have g : crossR b d ≠ 0 := by
    intro eq
    apply t
    rw [eq]
    simp [triple,crossR,inner]
  obtain ⟨i,hi,ui⟩ := scale_unit e
  obtain ⟨j,hj,uj⟩ := scale_unit f
  obtain ⟨l,hl,ul⟩ := scale_unit g
  refine ⟨_,_,_,ui,uj,ul,(perpendicular a b i).1,(perpendicular a b i).2,
    (perpendicular a c j).1,(perpendicular a c j).2,
    (perpendicular b d l).1,(perpendicular b d l).2,?_⟩
  rw [triple_scale]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hi hj) hl) t

#print axioms meet_limit
#print axioms normals

end SaddleMount.TrianglePair.Approx
end
