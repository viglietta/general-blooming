import GridAnchoredLattice

noncomputable section
namespace SaddleMount.TrianglePair.Approx.Grid.Anchored
open EffectivePlane ExplicitNormal TriangleTree.Deform

variable {α : Type} {e B k b : ℕ} {a b' c d : α} {f : α → R} {n : α → ℕ}

def size (B b k : ℕ) := scale (B+1+b) k
def exponent (B b k : ℕ) := bits (size B b k)
def width (B b k : ℕ) := b+exponent B b k

def point (B b k : ℕ) (a b' c d x : R) (i : ℕ) : V :=
  let path := polynomial (coarse b a) (coarse b b') (coarse b c) (coarse b d) i
  grid (width B b k) (mix (exponent B b k) (coarse b x) path)

def cloud (B b k : ℕ) (a b' c d : α) (f : α → R) (n : α → ℕ) :=
  fun i => point B b k (f a) (f b') (f c) (f d) (f i) (n i)

def On (b : ℕ) (x : R) := lift (grid b (coarse b x)) = x

theorem on_grid {p : ℕ} (h : p ≤ b) (x : I) : On b (lift (grid p x)) := by
  rw [On,coarse_grid h]

theorem on_mono {p : ℕ} {x : R} (t : On p x) (h : p ≤ b) : On b x := by
  exact t ▸ on_grid h (coarse p x)

structure Frame (b : ℕ) (f : α → R) (a b' c d : α) : Prop where
  independent : orient (f a) (f b') (f c) (f d) ≠ 0
  first : On b (f a)
  second : On b (f b')
  third : On b (f c)
  fourth : On b (f d)

theorem Frame.mono {p : ℕ} (t : Frame p f a b' c d) (h : p ≤ b) : Frame b f a b' c d :=
  ⟨t.independent,on_mono t.first h,on_mono t.second h,on_mono t.third h,on_mono t.fourth h⟩

theorem Frame.ne (t : Frame b f a b' c d) :
    signed (coarse b (f a)) (coarse b (f b')) (coarse b (f c)) (coarse b (f d)) ≠ 0 := by
  have h : Four.test f (a,b',c,d) ≠ 0 := t.independent
  rw [four_eq] at h
  intro z
  have eq := grid_triple b (coarse b (f a)) (coarse b (f b')) (coarse b (f c)) (coarse b (f d))
  rw [z,Int.cast_zero,mul_zero,t.first,t.second,t.third,t.fourth] at eq
  exact h eq

structure Aligned (k : ℕ) (n : α → ℕ) (a b c d : α) : Prop where
  inj : Function.Injective n
  small : ∀ i, n i ≤ 2^k
  first : n a = 0
  second : n b = 1
  third : n c = 2
  fourth : n d = 3

theorem Aligned.distinct (t : Aligned k n a b' c d) : Four.distinct (a,b',c,d) := by
  have u := t.first
  have v := t.second
  have w := t.third
  have z := t.fourth
  simp only [Four.distinct]
  grind

theorem unchanged (t : Aligned k n a b' c d) (B : ℕ) (r : Frame b f a b' c d) :
    let q := cloud B b k a b' c d f n
    lift (q a) = f a ∧ lift (q b') = f b' ∧ lift (q c) = f c ∧ lift (q d) = f d := by
  obtain ⟨i,j,l,m⟩ := fixed (coarse b (f a)) (coarse b (f b')) (coarse b (f c)) (coarse b (f d))
  simp only [cloud,point,t.first,t.second,t.third,t.fourth,i,j,l,m,width,mix_fixed]
  exact ⟨r.first,r.second,r.third,r.fourth⟩

theorem precise (t : Aligned k n a b' c d) (h : ∀ i, ‖f i‖ ≤ 2^B)
    (r : Frame b f a b' c d) (l : e+1 ≤ b) :
    Robust e B (width B b k) f (cloud B b k a b' c d f n) := by
  let x := fun i => coarse b (f i)
  let y := fun i => polynomial (x a) (x b') (x c) (x d) (n i)
  let m := size B b k
  have u (i) : ‖integerLift (x i)‖ ≤ (2:ℝ)^(B+1+b) := coarse_size b (h i)
  have v (i) : ‖integerLift (y i)‖ ≤ (2:ℝ)^m :=
    polynomial_size (u a) (u b') (u c) (u d) (t.small i)
  have w (i) : ‖integerLift (x i)‖ ≤ (2:ℝ)^m := (u i).trans (pow_le_pow_right₀
    (by norm_num) (by unfold m size scale; omega))
  apply robust (y:=fun i => mix (bits m) (x i) (y i)) t.distinct h
  · intro i
    have d := (dist_triangle _ _ _).trans_lt
      (add_lt_add_of_le_of_lt (mix_close b (w i) (v i)) (coarse_close b (f i)))
    apply d.trans_le
    have q := Quant.step_down l
    rw [Quant.step_split,show step 1 = 1/2 by norm_num [step]] at q
    linarith only [q]
  · intro i j l z hz
    have distinct : Four.distinct (n i,n j,n l,n z) :=
      ⟨t.inj.ne hz.1,t.inj.ne hz.2.1,t.inj.ne hz.2.2.1,t.inj.ne hz.2.2.2.1,
        t.inj.ne hz.2.2.2.2.1,t.inj.ne hz.2.2.2.2.2⟩
    exact mix_ne (nonzero r.ne distinct) (signed_lt (v i) (v j) (v l) (v z)) _ _ _ _

section
variable [DecidableEq α]

def index (a b c d : α) (n : α → ℕ) (i : α) :=
  if i = a then 0 else if i = b then 1 else if i = c then 2 else if i = d then 3 else n i+4

theorem indexed (h : Four.distinct (a,b',c,d)) (inj : Function.Injective n)
    (bound : ∀ i, n i ≤ 2^k) : Aligned (k+3) (index a b' c d n) a b' c d := by
  have u : b' ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b' ∧ d ≠ b' ∧ d ≠ c := h
  constructor
  · intro i j e
    have q : n i = n j → i = j := fun h => inj h
    unfold index at e
    grind
  · intro i
    have j := bound i
    have z := Nat.two_pow_pos k
    rw [pow_add]
    unfold index
    split_ifs <;> omega
  all_goals simp [index,u]

theorem regularize [Fintype α] (h : Four.distinct (a,b',c,d)) (g : ∀ i, ‖f i‖ ≤ 2^B)
    (r : Frame b f a b' c d) (e : ℕ) :
    let p := width B (b+e+1) ((Fintype.card α).log2.succ+3)
    ∃ q, Robust e B p f q ∧ lift (q a) = f a ∧ lift (q b') = f b' ∧
      lift (q c) = f c ∧ lift (q d) = f d := by
  let n := fun i => (Fintype.equivFin α i).val
  have inj : Function.Injective n := Fin.val_injective.comp (Fintype.equivFin α).injective
  have t := indexed h inj (fun i => rank_size (Fintype.equivFin α i).isLt)
  have u := r.mono (show b ≤ b+e+1 by omega)
  exact ⟨_,precise t g u (by omega),unchanged t B u⟩
end

#print axioms regularize
end SaddleMount.TrianglePair.Approx.Grid.Anchored
end
