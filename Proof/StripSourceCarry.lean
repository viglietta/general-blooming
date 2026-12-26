import StripSourceDesign
import HingeTime

namespace SaddleMount.Strip.Source
open EffectivePlane ExplicitNormal Develop

def advance (h : Hinge) (p : Plane) : Plane :=
  let z := rotate h.a h.b p.1
  (z,p.2+dot (z-p.1) h.o)

def carryPlanes : List Hinge → Plane → Plane
  | [],p => p
  | h::l,p => carryPlanes l (advance h p)

theorem rotate_sub (a b x y : V) : rotate a b (x-y) = rotate a b x - rotate a b y := by
  rw [rotate,reflect_sub,reflect_sub]; rfl

theorem rotate_smul (a b x : V) (t : ℚ) : rotate a b (t • x) = t • rotate a b x := by
  rw [rotate,reflect_smul,reflect_smul]; rfl

theorem rotation_inner (a b x y : V) : dot (rotate a b x) (rotate a b y) = dot x y := by
  have e (z x y : V) : dot (reflect z x) (reflect z y) = dot x y := by
    by_cases h : z = 0
    · simp [h,reflect]
    · exact reflect_inner h x y
  rw [rotate,rotate,e,e]

theorem advance_sub (h : Hinge) (x y : Plane) : advance h (x-y) = advance h x - advance h y := by
  simp only [advance,Prod.fst_sub,Prod.snd_sub,rotate_sub]
  refine Prod.ext rfl ?_
  simp only [Prod.snd_sub,dot_sub]
  ring

theorem advance_smul (h : Hinge) (p : Plane) (t : ℚ) : advance h (t • p) = t • advance h p := by
  simp only [advance,Prod.smul_fst,Prod.smul_snd,rotate_smul]
  refine Prod.ext rfl ?_
  simp only [Prod.smul_snd,smul_eq_mul,dot_sub,dot_scale]
  ring

theorem carry_sub (l : List Hinge) (x y : Plane) :
    carryPlanes l (x-y) = carryPlanes l x - carryPlanes l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons h l ih => rw [carryPlanes,advance_sub,ih]; rfl

theorem carry_smul (l : List Hinge) (p : Plane) (t : ℚ) :
    carryPlanes l (t • p) = t • carryPlanes l p := by
  induction l generalizing p with
  | nil => rfl
  | cons h l ih => rw [carryPlanes,advance_smul,ih]; rfl

theorem carry_add (l : List Hinge) (x y : Plane) :
    carryPlanes l (x+y) = carryPlanes l x + carryPlanes l y := by
  rw [show x+y = x-(-1:ℚ) • y by simp,carry_sub,carry_smul]
  simp

theorem carry_dot (l : List Hinge) (x y : Plane) :
    dot (carryPlanes l x).1 (carryPlanes l y).1 = dot x.1 y.1 := by
  induction l generalizing x y with
  | nil => rfl
  | cons h l ih =>
    rw [carryPlanes,carryPlanes,ih]
    exact rotation_inner h.a h.b x.1 y.1

theorem carry_turn (l : List Hinge) (a b p : Plane) :
    carryPlanes l (rotatePlane a b p) =
      rotatePlane (carryPlanes l a) (carryPlanes l b) (carryPlanes l p) := by
  have e : carryPlanes l (pole a b) = pole (carryPlanes l a) (carryPlanes l b) := by
    rw [pole_eq,pole_eq,carry_smul,carry_add]
  simp only [rotatePlane,carry_sub,carry_smul,←e,carry_dot]

theorem carry_fresh (l : List Hinge) (a n : Plane) (r : ℚ) :
    carryPlanes l (fresh r a n) = fresh r (carryPlanes l a) (carryPlanes l n) := by
  rw [fresh,carry_add,carry_smul,carry_smul]; rfl

theorem carry_vector (l : List Hinge) (p : Plane) {x y : V} (e : x-y = p.1) :
    applyPath l x - applyPath l y = (carryPlanes l p).1 := by
  induction l generalizing x y p with
  | nil => exact e
  | cons h l ih =>
    rw [applyPath,applyPath,carryPlanes]
    apply ih
    rw [Hinge.act,turn_sub,e]; rfl

theorem carry_eval (l : List Hinge) (p : Plane) (x : V) :
    dot (carryPlanes l p).1 (applyPath l x) - (carryPlanes l p).2 = dot p.1 x - p.2 := by
  induction l generalizing p x with
  | nil => rfl
  | cons h l ih =>
    rw [applyPath,carryPlanes,ih,Hinge.act,ExplicitNormal.turn]
    simp only [advance,dot_sub]
    rw [dot_comm,dot_add,dot_comm h.o,rotation_inner,dot_sub,dot_comm x,dot_comm h.o]
    ring

def direct (l : List Hinge) (p : Plane) : Plane :=
  let t := applyPath l 0
  let z := applyPath l p.1 - t
  (z,p.2+dot z t)

theorem direct_eq (l : List Hinge) (p : Plane) : direct l p = carryPlanes l p := by
  have e := carry_eval l p 0
  rw [show dot p.1 0 = 0 by simp [dot]] at e
  unfold direct
  simp only [carry_vector l p (sub_zero p.1)]
  exact Prod.ext rfl (by dsimp; linarith only [e])

#print axioms direct_eq
#print axioms carry_turn
end SaddleMount.Strip.Source
