import ExtractDefs

noncomputable section
namespace SmallLock.Extraction
open SaddleShell FiniteDrawing

variable {α : Type} {D : Data α} {f g : α} {p q P Q : Point}
    {a t i : ℝ} {N : Flattening D} {x y : ℝ → Point}

def trace (N : Flattening D) (a : ℝ) (f : α) (p : Point) (t : ℝ) :=
  a • N.send f p t

structure Traced (N : Flattening D) (a : ℝ) (f : α)
    (p : Point) (x : ℝ → Point) : Prop where
  mem : p ∈ polygon D f
  cont : Continuous x
  atTime : ∀ t ∈ Set.Icc (0:ℝ) 4, x t = a • N.send f p t

theorem vertex (h : (p,P) ∈ D f) : p ∈ polygon D f :=
  subset_convexHull ℝ _ ⟨(p,P),h,rfl⟩

theorem traced (N : Flattening D) (a : ℝ) (h : (p,P) ∈ D f) :
    Traced N a f p (trace N a f p) :=
  ⟨vertex h,(show Continuous (fun _ : ℝ => a) from continuous_const).smul (N.continuous _ _ (vertex h)),fun _ _ => rfl⟩

theorem Traced.start (h : Traced N a f p x) : x 0 = a • p := by
  rw [h.atTime 0 (by norm_num), N.start _ _ h.mem]

theorem Traced.carry (h : Traced N a f p x) (hi : (p,P) ∈ D f) (hj : (p,P) ∈ D g) :
    Traced N a g p x := by
  exact ⟨vertex hj,h.cont,fun t ht => (h.atTime t ht).trans
    (congrArg (a • ·) (N.retains f g (p,P) hi hj t ht))⟩

theorem scale_sqDist (a : ℝ) (p q : Point) :
    sqDist (a • p) (a • q) = a^2 * sqDist p q := by
  simp only [sqDist,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Traced.dist (h : Traced N a f p x) (k : Traced N a f q y)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    sqDist (x t) (y t) = sqDist (a • p) (a • q) := by
  rw [h.atTime t ht,k.atTime t ht,scale_sqDist,scale_sqDist,N.rigid f p h.mem q k.mem t ht]

theorem scale_mix (a : ℝ) (p q : Point) (i : ℝ) :
    a • mix3 p q i = mix3 (a • p) (a • q) i := by
  ext <;> simp [mix3] <;> ring

theorem as_affine (p q : Point) (i : ℝ) : mix3 p q i = (1-i) • p + i • q := by
  ext <;> simp [mix3]

theorem in_mix (hp : p ∈ polygon D f) (hq : q ∈ polygon D f) (hi : i ∈ Set.Ioo (0:ℝ) 1) :
    mix3 p q i ∈ polygon D f := by
  rw [as_affine]
  exact convex_convexHull ℝ _ hp hq (sub_nonneg.mpr hi.2.le) hi.1.le (by ring)

theorem Traced.mix (h : Traced N a f p x) (k : Traced N a f q y)
    (hi : i ∈ Set.Ioo (0:ℝ) 1) :
    Traced N a f (mix3 p q i) (fun t => mix3 (x t) (y t) i) := by
  refine ⟨in_mix h.mem k.mem hi,?_,?_⟩
  · simp only [as_affine]
    exact ((show Continuous (fun _ : ℝ => 1-i) from continuous_const).smul h.cont).add ((show Continuous (fun _ : ℝ => i) from continuous_const).smul k.cont)
  intro t ht
  have rigid : IsRigid (polygon D f) (fun v => N.send f v t) :=
    fun v hv w hw => N.rigid f v hv w hw t ht
  have aff : N.send f (mix3 p q i) t = mix3 (N.send f p t) (N.send f q t) i := by
    rw [as_affine,as_affine]
    exact weighted rigid h.mem k.mem (by ring) (by rw [← as_affine]; exact in_mix h.mem k.mem hi)
  rw [h.atTime t ht,k.atTime t ht,aff,scale_mix]

theorem Traced.separate (h : Traced N a f p x) (k : Traced N a g q y)
    (ha : a ≠ 0) (no : ¬ N.Collision f g) (hp : FaceInterior D f p) (hq : FaceInterior D g q)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) : x t ≠ y t := by
  intro he
  rw [h.atTime t ht,k.atTime t ht] at he
  apply no
  refine ⟨t,ht,p,q,hp,hq,?_⟩
  simpa only [inv_smul_smul₀ ha] using congrArg (a⁻¹ • ·) he

end SmallLock.Extraction
