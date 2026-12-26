import SolverBookHingeCarry

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

open Joint (tip)
variable {n m : ℕ} {μ p ψ : ℝ} {A : Profile n μ} {C : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)} {k rev : Bool}
  {E G F B : Placement} {H J : Side}
open Blade (source source_spec source_cancel)

theorem Turns.reversed (m : Turns F B H J k ψ) : Turns B F J H k ψ := by
  constructor
  intro P Q e
  rw [m.sections _ _ e.symm,Joint.reverse_leaf]

def spread (D t ψ : ℝ) := D*sin ψ - t*cos ψ

theorem shuttle_depth
    (m : Turns F B H J k ψ)
    (u : plane k H X = (sign k*p*D,sign k*p*t)) (v : Y.2.2 = p*t)
    (z : Q.2.2 = p*t) :
    (source B ((shuttle F B X Y).f Q)).2.2 = p*spread D t ψ := by
  have g : source B ((shuttle F B X Y).f Q) = source B (F.f X) + (Q-Y) := by
    apply B.injective
    rw [source_spec,triple,source_spec]
    rfl
  have h := m.reversed.sections _ _ (source_spec B (F.f X))
  rw [u] at h
  have l := congrArg Prod.snd h
  rw [g]
  simp only [Prod.snd_add,Prod.snd_sub,z,v,sub_self,add_zero]
  apply mul_left_cancel₀ (show sign k ≠ 0 by cases k <;> norm_num [sign])
  simp only [plane,inLeaf] at l
  unfold spread
  linear_combination l

def Layers (F : Placement) (L : ℝ → Placement) (t T : ℝ) :=
  ∀ p Q, Q.2.2 = p*t → (source F ((L p).f Q)).2.2 = p*T

variable {T : ℝ} {L : ℝ → Placement}

theorem Layers.basic (F : Placement) (t : ℝ) :
    Layers F (fun _ => F) t t := by
  intros p Q e
  rw [source_cancel,e]

theorem Layers.resolve (l : Layers F L t T) (a : 0 < T)
    (u : P.2.2 = x*t) (v : Q.2.2 = y*t) (e : (L x).f P = (L y).f Q) :
    x = y ∧ P = Q := by
  have h := l x P u
  rw [e,l y Q v] at h
  have w := mul_right_cancel₀ a.ne' h
  subst y
  exact ⟨rfl,(L x).injective e⟩

namespace Arm

variable (g : Arm A C i j k rev φ)

include g in
theorem height (m : Turns F B (A.K i) (C.K j) k ψ) :
    Layers B (rear A C i j rev F B) (thickness μ)
      (spread (offset μ φ) (thickness μ) ψ) := by
  intro p Q z
  obtain ⟨_,_,x,y⟩ := g.paired false
  exact shuttle_depth m (Joint.trip A i (xor rev false) p x).sectionAt
    (Joint.trip C j false p y).depth z

theorem inherit_shift (w : biased E F) :
    source B ((rear A C i j rev E B p).f Q) =
      source B (E.f (source F ((rear A C i j rev F B p).f Q))) := by
  congr 1
  exact (outer w).mpr (source_spec F _ ) |>.symm

end Arm

theorem Turns.flat (m : Turns F B H J k π) :
    (source B P).2.2 = (source F P).2.2 := by
  have a := m.sections _ _ ((source_spec F P).trans (source_spec B P).symm)
  have b := congrArg Prod.snd a
  simp only [plane,inLeaf,sin_pi,cos_pi,mul_zero,mul_neg_one,zero_sub,neg_neg] at b
  exact mul_left_cancel₀ (by cases k <;> norm_num [sign] : sign k ≠ 0) b.symm

namespace Arm
variable (g : Arm A C i j k rev φ)
include g

theorem flat (m : Turns F B (A.K i) (C.K j) k π)
    (w : ∀ p, biased (L p) F) (l : Layers F L (thickness μ) T) :
    Layers B (fun p => rear A C i j rev (L p) B p) (thickness μ) T := by
  intro p Q z
  have t := g.height m p Q z
  simp only [spread,sin_pi,cos_pi,mul_zero,mul_neg_one,zero_sub,neg_neg] at t
  rw [m.flat] at t
  rw [inherit_shift (w p),m.flat,l p _ t]

#print axioms flat
#print axioms height
end Arm
end TriangleTree.Book.Jacket.HingeTurn
