import Calibrate

noncomputable section
namespace FreeNet.Cal
open SaddleShell SaddleKin SaddleKin.Frame Set

variable {ι : Type*} {H : Ports ι} {μ : ℝ} {F : Family H μ} {C : Cuts F}
variable (K : Cal C)

def home (p : C.Mark none) := p.home
theorem preserves_home : preserves (home (C := C)) := by intro p q hp hq; rfl

def lower (f : C.Mark none → Point) (u : Point) : Point :=
  let y := Tripod.step (f K.o) (f K.y) K.d
  let z := Tripod.step (f K.o) (f K.z) K.d
  let v := sub (xyz u) (xyz (f K.o))
  (dot (cross y z) v,dot y v,dot z v)

def align (f : C.Mark none → Point) (u : Point) : Point :=
  (K.samples home preserves_home).frame.basis.symm (K.lower f u)

theorem aligned (f : C.Mark none → Point) (h : preserves f) (u : Point) :
    K.align f u =
      (K.samples home preserves_home).frame.basis.symm ((K.samples f h).frame.basis u) := rfl

theorem align_home (u : Point) : K.align home u = u := by
  rw [K.aligned _ preserves_home,Homeomorph.symm_apply_apply]

theorem align_root (f : C.Mark none → Point) (h : preserves f) (p : C.Mark none)
    (hp : p.on .front) : K.align f (f p) = p.home := by
  rw [K.aligned f h]
  apply (K.samples home preserves_home).frame.basis.injective
  rw [Homeomorph.apply_symm_apply,K.reads f h p hp]
  exact (K.reads home preserves_home p hp).symm

theorem align_rigid (f : C.Mark none → Point) (h : preserves f) (p q : Point) :
    sqDist (K.align f p) (K.align f q) = sqDist p q := by
  rw [K.aligned f h,K.aligned f h,← (K.samples home preserves_home).frame.rigid,
    Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,(K.samples f h).frame.rigid]

theorem align_inj (f : C.Mark none → Point) (h : preserves f) :
    Function.Injective (K.align f) := by
  intro p q he
  rw [K.aligned f h,K.aligned f h] at he
  exact (K.samples f h).frame.basis.injective
    ((K.samples home preserves_home).frame.basis.symm.injective he)

theorem align_fixed (f : C.Mark none → Point) (h : ∀ p, p.on .front → f p = p.home)
    (u : Point) : K.align f u = u := by
  have eq : K.lower f u = K.lower home u := by
    simp only [lower,home,h _ K.fo,h _ K.fy,h _ K.fz]
  rw [align,eq]
  exact K.align_home u

theorem continuous_align (f : ℝ → C.Mark none → Point) (hf : ∀ p, Continuous (fun t => f t p))
    {v : ℝ → Point} (hv : Continuous v) : Continuous (fun t => K.align (f t) (v t)) := by
  apply (K.samples home preserves_home).frame.basis.symm.continuous.comp
    (f := fun t => K.lower (f t) (v t))
  have ho := hf K.o
  have hy := hf K.y
  have hz := hf K.z
  simp only [lower,Tripod.step,xyz,cross,dot,sm,sub]
  fun_prop

end FreeNet.Cal
