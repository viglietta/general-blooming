import IntegerTrianglePair
import DevelopShared

namespace SaddleMount.TrianglePair.Wing
open ExplicitNormal EffectivePlane Develop
open FreeNet.BitGrid (Height)

def frame : List V → V → V
  | [], p => p
  | x::xs, p => frame xs (reflect x p)

theorem frame_dot (l : List V) (h : ∀ x ∈ l, x ≠ 0) (p q : V) :
    dot (frame l p) (frame l q) = dot p q := by
  induction l generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    simp only [frame]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),reflect_inner (h x (by simp))]

theorem frame_bound {k j : ℕ} (l : List V) (h : ∀ x ∈ l, Bound k x)
    {p : V} (a : Shared j p) :
    Shared (j+l.length*(24*k+12)) (frame l p) := by
  induction l generalizing p j with
  | nil => simpa [frame]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (reflected a (h x (List.mem_cons_self ..)))
    simpa only [frame,List.length_cons,add_mul,one_mul,add_assoc,add_left_comm,add_comm] using t

def reach (p d : V) (t : ℚ) := p + t • d

def projectRay (p d f m : V) := reach p d (dot (f-p) m / dot d m)

theorem incidence_ray {d m : V} (e : dot d m ≠ 0) (p f : V) :
    dot (projectRay p d f m) m = dot f m := by
  rw [projectRay,reach,dot_add,dot_scale,div_mul_cancel₀ _ e,dot_sub]
  ring

theorem rank_formula (p d f m : V) :
    projectRay p d f m =
    (p - dot p m • ((dot d m)⁻¹ • d)) + dot f m • ((dot d m)⁻¹ • d) := by
  rw [projectRay,reach,dot_sub,div_eq_mul_inv,← smul_smul,sub_smul]
  abel

theorem project_bound {j k : ℕ} {p d f m : V} (hp : Shared j p)
    (hd : Bound k d) (hf : Bound k f) (hm : Bound k m) :
    Shared (j+(63*k+22)) (projectRay p d f m) := by
  have i : Height (3*(k+k)+2) (((dot d m)⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv]
    exact (hd.inner hm).inv
  have a := hd.smul i
  rw [rank_formula]
  exact ((rankOne hp (start hm) (start a)).add (start (a.smul (hf.inner hm)))).mono
    (by omega)

structure Cast where
  d : V
  f : V
  m : V

def Cast.small (s : Cast) (k : ℕ) := Bound k s.d ∧ Bound k s.f ∧ Bound k s.m

def run : List Cast → V → V
  | [], p => p
  | s::ss, p => run ss (projectRay p s.d s.f s.m)

theorem run_bound {j k : ℕ} (l : List Cast) (h : ∀ x ∈ l, x.small k)
    {p : V} (a : Shared j p) :
    Shared (j+l.length*(63*k+22)) (run l p) := by
  induction l generalizing p j with
  | nil => simpa [run]
  | cons x xs ih =>
    obtain ⟨d,f,m⟩ := h x (List.mem_cons_self ..)
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (project_bound a d f m)
    simpa only [run,List.length_cons,add_mul,one_mul,add_assoc,add_left_comm,add_comm] using t

def normal : V := (0,0,1)

structure Side where
  tape : List V
  parent : V
  turn : V
  child : V
  base : V
  other : V

namespace Side
variable (s : Side)

def before := frame s.tape s.parent
def direction := frame (s.turn::s.tape) s.child
def n := frame (s.turn::s.tape) normal

structure Valid : Prop where
  tape_ok : ∀ x ∈ s.tape, x ≠ 0
  proper : s.turn ≠ 0
  rests : dot s.parent normal = 0
  fixes : dot s.parent s.turn = 0
  planar : dot s.child normal = 0
  axis : ∃ a : ℚ, s.other = reach s.base s.before a

theorem extended (h : s.Valid) : ∀ x ∈ s.turn::s.tape, x ≠ 0 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|e
  · exact h.proper
  · exact h.tape_ok _ e

theorem parent_fixed (h : s.Valid) :
    frame (s.turn::s.tape) s.parent = s.before := by
  rw [frame,reflect_fixed h.fixes]
  rfl

theorem triangle (h : s.Valid) (t : ℚ) :
    Face s.base s.other (reach s.base s.direction t) s.n := by
  have j := frame_dot _ (s.extended h) normal normal
  have p := frame_dot _ (s.extended h) s.parent normal
  have q := frame_dot _ (s.extended h) s.child normal
  rw [s.parent_fixed h,h.rests] at p
  rw [h.planar] at q
  have unit : dot s.n s.n = 1 := j.trans (by norm_num [normal,dot])
  obtain ⟨a,r⟩ := h.axis
  refine ⟨⟨unit,?_⟩,⟨unit,?_⟩⟩
  · rw [r,reach,dot_add,dot_scale,n,p,mul_zero,add_zero]
  · rw [reach,dot_add,dot_scale,direction,n,q,mul_zero,add_zero]

end Side

def frontTip (a : Side) := reach a.base a.direction 1
def rearTip (a b : Side) (m : V) := projectRay b.base b.direction (frontTip a) m

theorem step {a b : Side} (u : a.Valid) (v : b.Valid) {m : V}
    (e : dot m m = 1) (h : dot b.direction m ≠ 0) :
    Face a.base a.other (frontTip a) a.n ∧
    Face b.base b.other (rearTip a b m) b.n ∧
    Seed (frontTip a) (rearTip a b m) m :=
  ⟨a.triangle u 1,b.triangle v _,e,(incidence_ray h _ _).symm⟩

#print axioms frame_bound
#print axioms run_bound
#print axioms step
end SaddleMount.TrianglePair.Wing
