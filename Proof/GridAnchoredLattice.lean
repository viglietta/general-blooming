import GridAnchoredMix

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid.Anchored
open EffectivePlane ExplicitNormal TriangleTree.Deform FreeNet.BitGrid

variable {α : Type} {p B : ℕ}

theorem extend_four {a b c d i j : α} (hd : Four.distinct (a,b,c,d)) (h : i ≠ j) :
    ∃ x y : α, Four.distinct (i,j,x,y) := by
  by_contra no
  have t (u v : α) : ¬ Four.distinct (i,j,u,v) := fun x => no ⟨u,v,x⟩
  have := t a b
  have := t a c
  have := t a d
  have := t b c
  have := t b d
  have := t c d
  simp only [Four.distinct] at *
  grind

theorem grid_sep {x y : I} (h : lift (grid p x) ≠ lift (grid p y)) :
    step p^2 ≤ len (lift (grid p x)-lift (grid p y)) := by
  have e : x ≠ y := fun t => h (by rw [t])
  have neq (a : x.1 = y.1) (b : x.2.1 = y.2.1) : x.2.2 ≠ y.2.2 :=
    fun h => e (Prod.ext a (Prod.ext b h))
  let u := lift (grid p x)
  let v := lift (grid p y)
  have tx (r : x.1 ≠ y.1) : step p^2 ≤ (u.1-v.1)^2 := by
    have q := pow_le_pow_left₀ (step_pos p).le (first_difference p r) 2
    rw [sq_abs] at q
    exact q
  have ty (r : x.2.1 ≠ y.2.1) : step p^2 ≤ (u.2.1-v.2.1)^2 := by
    have q := pow_le_pow_left₀ (step_pos p).le (first_difference p r) 2
    rw [sq_abs] at q
    exact q
  have tz (r : x.2.2 ≠ y.2.2) : step p^2 ≤ (u.2.2-v.2.2)^2 := by
    have q := pow_le_pow_left₀ (step_pos p).le (first_difference p r) 2
    rw [sq_abs] at q
    exact q
  change _ ≤ len (u-v)
  simp only [len,inner,Prod.fst_sub,Prod.snd_sub]
  by_cases a : x.1 = y.1
  · by_cases b : x.2.1 = y.2.1
    · linarith only [tz (neq a b),sq_nonneg (u.1-v.1),sq_nonneg (u.2.1-v.2.1)]
    · linarith only [ty b,sq_nonneg (u.1-v.1),sq_nonneg (u.2.2-v.2.2)]
  · linarith only [tx a,sq_nonneg (u.2.1-v.2.1),sq_nonneg (u.2.2-v.2.2)]

theorem grid_coordinate {i : ℤ} (h : |(fraction p i:ℝ)| ≤ 2^(B+1)) :
    Height (B+1+p) (fraction p i:ℝ) := by
  refine ⟨i,2^p,by positivity,?_,?_,?_⟩
  · rw [fraction_spec,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p),
      div_le_iff₀ (by positivity),←pow_add] at h
    exact_mod_cast h
  · rw [abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · rw [fraction_spec]
    push_cast
    field_simp

theorem grid_height {v : I} (h : ‖lift (grid p v)‖ ≤ 2^(B+1)) : Bound (B+1+p) (grid p v) := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  exact ⟨grid_coordinate h.1,grid_coordinate h.2.1,grid_coordinate h.2.2⟩

theorem robust {e : ℕ} {a b c d : α} {f : α → R} {y : α → I}
    (ex : Four.distinct (a,b,c,d)) (h : ∀ i, ‖f i‖ ≤ 2^B)
    (near : ∀ i, dist (lift (grid p (y i))) (f i) < step e)
    (nz : ∀ i j k l : α, Four.distinct (i,j,k,l) → signed (y i) (y j) (y k) (y l) ≠ 0) :
    Robust e B p f (fun i => grid p (y i)) := by
  have bound (i) := norm_bound (near i) (h i)
  have m : margin p (fun i => grid p (y i)) := by
    rintro ⟨i,j,k,l⟩ d
    rw [four_eq]
    exact grid_margin p (nz i j k l d)
  refine ⟨⟨near,fun i => grid_height (bound i),⟨y,rfl⟩,m⟩,?_,bound,
    fun i => square_close (near i),m.general⟩
  intro i j neq
  apply grid_sep
  obtain ⟨u,v,t⟩ := extend_four ex neq
  have e := m.triple_bound (x:=i) (a:=j) (b:=u) (c:=v) t
  intro eq
  rw [eq,sub_self] at e
  simpa [triple,inner,step_pos] using (step_pos _).trans_le e

#print axioms robust
end SaddleMount.TrianglePair.Approx.Grid.Anchored
end
