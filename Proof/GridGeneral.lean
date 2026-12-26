import GridDyadic

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid
open EffectivePlane ExplicitNormal TriangleTree.Deform

def integerLift (x : I) : R := (x.1,x.2.1,x.2.2)

theorem lift_grid (p : ℕ) (x : I) : lift (grid p x) = step p • integerLift x := by
  ext <;> simp [lift,grid,fraction_spec,step,integerLift,div_eq_mul_inv,mul_comm]

theorem integer_triple (x a b c : I) :
    triple (integerLift a-integerLift x) (integerLift b-integerLift x)
      (integerLift c-integerLift x) = (signed x a b c : ℝ) := by
  simp [triple,inner,crossR,integerLift,signed,vol]

theorem grid_triple (p : ℕ) (x a b c : I) :
    triple (lift (grid p a)-lift (grid p x)) (lift (grid p b)-lift (grid p x))
      (lift (grid p c)-lift (grid p x)) = step (3*p) * (signed x a b c : ℝ) := by
  rw [lift_grid,lift_grid,lift_grid,lift_grid,← smul_sub,← smul_sub,← smul_sub,
    triple_scale,integer_triple]
  rw [show 3*p = p+p+p by omega]
  simp only [step,pow_add]
  ring

theorem grid_margin (p : ℕ) {x a b c : I} (h : signed x a b c ≠ 0) :
    step (3*p) ≤ |triple (lift (grid p a)-lift (grid p x)) (lift (grid p b)-lift (grid p x))
      (lift (grid p c)-lift (grid p x))| := by
  have t : (1:ℝ) ≤ |(signed x a b c:ℝ)| := by
    have z := abs_pos.mpr h
    exact_mod_cast (show (1:ℤ) ≤ |signed x a b c| by omega)
  rw [grid_triple,abs_mul,abs_of_pos (step_pos _)]
  exact le_mul_of_one_le_right (step_pos _).le t

variable {α : Type}

def margin (p : ℕ) (q : α → V) :=
  ∀ i : Four α, Four.distinct i →
    step (3*p) ≤ |Four.test (fun j => lift (q j)) i|

theorem margin.general {q : α → V} {p : ℕ} (h : margin p q) :
    General (fun j => lift (q j)) :=
  fun i hi => abs_pos.mp (lt_of_lt_of_le (step_pos _) (h i hi))

theorem margin.triple_bound {q : α → V} {p : ℕ} (h : margin p q)
    {x a b c : α} (e : Four.distinct (x,a,b,c)) :
    step (3*p) ≤ |triple (lift (q a)-lift (q x)) (lift (q b)-lift (q x))
      (lift (q c)-lift (q x))| := by
  have d : triple (lift (q a)-lift (q x)) (lift (q b)-lift (q x))
      (lift (q c)-lift (q x)) = Four.test (fun j => lift (q j)) (x,a,b,c) := by
    simp only [Four.test,orient,SaddleShell.volume,triple,inner,crossR]
    ring
  rw [d]
  exact h _ e

theorem point_margin {k : ℕ} (b : ℕ) (f : α → R) {n : α → ℕ}
    (inj : Function.Injective n) (bound : ∀ x, n x ≤ 2^k) :
    margin (tier b k) (fun i => point b k (f i) (n i)) := by
  rintro ⟨x,a,b',c⟩ e
  have h : a ≠ x ∧ b' ≠ x ∧ c ≠ x ∧ b' ≠ a ∧ c ≠ a ∧ c ≠ b' := e
  obtain ⟨ax,bx,cx,ba,ca,cb⟩ := h
  have d : Four.distinct (n x,n a,n b',n c) :=
    ⟨inj.ne ax,inj.ne bx,inj.ne cx,inj.ne ba,inj.ne ca,inj.ne cb⟩
  have t := tag_general (bound x) (bound a) (bound b') (bound c) d
    (coarse b (f x)) (coarse b (f a)) (coarse b (f b')) (coarse b (f c))
  have g := grid_margin (tier b k) t
  let q := fun i => point b k (f i) (n i)
  have id : Four.test (fun j => lift (q j)) (x,a,b',c) =
      triple (lift (q a)-lift (q x)) (lift (q b')-lift (q x)) (lift (q c)-lift (q x)) := by
    simp only [Four.test,orient,SaddleShell.volume,triple,inner,crossR]
    ring
  rw [id]
  exact g

def costs (b n : ℕ) := tier b n.log2.succ

theorem rank_size {i n : ℕ} (hi : i < n) : i ≤ 2^(n.log2.succ) :=
  le_of_lt (hi.trans (Nat.lt_log2_self))

structure Fits (b B p : ℕ) (f : α → R) (q : α → V) : Prop where
  close : ∀ i, dist (lift (q i)) (f i) < step b
  height : ∀ i, Bound (B+1+p) (q i)
  shared : ∃ y : α → I, q = fun i => grid p (y i)
  clear : margin p q

theorem build {k B : ℕ} (b : ℕ) {f : α → R} {n : α → ℕ}
    (h : ∀ i, ‖f i‖ ≤ 2^B) (inj : Function.Injective n) (bound : ∀ i, n i ≤ 2^k) :
    Fits b B (tier b k) f (fun i => point b k (f i) (n i)) :=
  ⟨fun i => point_error _ _ (bound i),fun i => point_bound _ (bound i) (h i),
    ⟨fun i => tag k (coarse b (f i)) (n i),rfl⟩,point_margin b f inj bound⟩

theorem regularize {B : ℕ} [Fintype α] (b : ℕ) {f : α → R} (h : ∀ i, ‖f i‖ ≤ 2^B) :
    ∃ q : α → V, Fits b B (costs b (Fintype.card α)) f q := by
  let n := fun i => (Fintype.equivFin α i).val
  have inj : Function.Injective n := (Fin.val_injective).comp (Fintype.equivFin α).injective
  exact ⟨_,build b h inj (fun i => rank_size (Fintype.equivFin α i).isLt)⟩

theorem explicit_list {B : ℕ} (b : ℕ) {xs : List R} (h : ∀ x ∈ xs, ‖x‖ ≤ 2^B) :
    Fits b B (costs b xs.length) xs.get
      (fun i => point b xs.length.log2.succ (xs.get i) i.val) :=
  build b (fun i => h _ (List.get_mem xs i)) Fin.val_injective (fun i => rank_size i.isLt)

#print axioms grid_margin
#print axioms regularize
#print axioms explicit_list

end SaddleMount.TrianglePair.Approx.Grid
end
