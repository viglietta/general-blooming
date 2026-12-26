import LockFrame

noncomputable section
namespace SmallLock.Base
open SaddleShell SaddleKin SaddleKin.Frame

variable {b : Base} {R S O : Point}

def moving (b : Base) (p q r x : Point) : Point :=
  let v := sub (xyz x) (xyz p)
  let y := b.axis p q
  let z := b.second p q r
  (dot (cross y z) v, dot y v, dot z v)

def Fits.align (g : b.Fits R S O) (p q r x : Point) :=
  g.frame.basis.symm (b.moving p q r x)

theorem Fits.align0 (g : b.Fits R S O) (x : Point) :
    g.align R S O x = x := g.frame.basis.symm_apply_apply x

theorem Fits.continuous (g : b.Fits R S O) {p q r x : ℝ → Point} (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun t => g.align (p t) (q t) (r t) (x t)) := by
  apply g.frame.basis.symm.continuous.comp (f := fun t => b.moving (p t) (q t) (r t) (x t))
  simp only [moving,axis,second,xyz,sm,sub,cross,dot]
  fun_prop

theorem Fits.normalizes (g : b.Fits R S O) {p q r : Point} (k : b.Fits p q r) :
    g.align p q r p = R ∧ g.align p q r q = S ∧ g.align p q r r = O := by
  have identify (x y : Point) (e : k.frame.basis x = g.frame.basis y) :
      g.align p q r x = y := (g.frame.basis.symm_apply_eq).mpr e
  exact ⟨identify _ _ (k.images.1.trans g.images.1.symm),
    identify _ _ (k.images.2.1.trans g.images.2.1.symm),
    identify _ _ (k.images.2.2.trans g.images.2.2.symm)⟩

theorem Fits.isometry (g : b.Fits R S O) {p q r : Point} (k : b.Fits p q r) (x y : Point) :
    sqDist (g.align p q r x) (g.align p q r y) = sqDist x y := by
  change sqDist (g.frame.basis.symm (k.frame.basis x)) (g.frame.basis.symm (k.frame.basis y)) = _
  rw [← g.frame.rigid, Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,k.frame.rigid]

theorem Fits.inj (g : b.Fits R S O) {p q r : Point} (k : b.Fits p q r) :
    Function.Injective (g.align p q r) :=
  fun _ _ e => k.frame.basis.injective (g.frame.basis.symm.injective e)

theorem mixes {f : Point → Point} (iso : ∀ x y, sqDist (f x) (f y) = sqDist x y)
    (x y : Point) (s : ℝ) : f (mix3 x y s) = mix3 (f x) (f y) s := by
  have key (v w : Point) : mix3 v w s = (1-s) • v + s • w := by
    ext <;> simp [mix3]
  rw [key,key]
  exact FiniteDrawing.weighted (s := Set.univ) (f := f)
    (fun a _ b _ => iso a b) (Set.mem_univ _) (Set.mem_univ _) (by ring) (Set.mem_univ _)

theorem Fits.flat (g : b.Fits R S O) {p q r : Point} (k : b.Fits p q r)
    {T : Set Point} (z : ∀ x ∈ T, x.2.2 = 0) : PlanarFace (g.align p q r '' T) := by
  refine ⟨g.align p q r (0,0,1),g.align p q r (0,0,-1),fun e => ?_,?_⟩
  · have ne := congrArg (fun t : Point => t.2.2) (g.inj k e)
    norm_num at ne
  rintro _ ⟨x,hx,rfl⟩
  rw [g.isometry k,g.isometry k]
  simp only [sqDist,z x hx]
  ring

end SmallLock.Base
