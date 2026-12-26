import SolverBookHingeLine
import SolverSampleShellLinked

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

structure Arm {n m : ℕ} (A : Profile n μ) (C : Profile m μ)
    (i : Fin (n+1)) (j : Fin (m+1)) (k rev : Bool) (φ : ℝ) : Prop where
  joint : Joint A.E C.E (A.K i) (C.K j) μ φ k
  paired : Spread.Matched A.K C.K i j k rev (offset μ φ)
  old : ∀ f, A.E.f (tip A i (xor rev f) 0) = C.E.f (tip C j f 0)

def aligned (A : Profile n μ) (C : Profile m μ)
    (i : Fin (n+1)) (j : Fin (m+1)) (rev : Bool) (F B : Placement) :=
  ∀ f, F.f (tip A i (xor rev f) 0) = B.f (tip C j f 0)

def biased (E F : Placement) :=
  ∀ P Q, E.f P - E.f Q = F.f P - F.f Q

theorem same : biased E E := fun _ _ => rfl

theorem bias : biased (shuttle E F X Y) F := by
  intros P Q
  simp [shuttle]

theorem parallel_rear : biased (rear A C i j rev F B p) B := bias

theorem outer (z : biased E F) :
    E.f P = (shuttle E B X Y).f Q ↔ F.f P = (shuttle F B X Y).f Q := by
  unfold shuttle
  rw [← sub_eq_iff_eq_add',z,sub_eq_iff_eq_add']

namespace Arm

variable (g : Arm A C i j k rev φ)
include g

theorem replay (a : aligned A C i j rev F B) (z : biased E F)
    (s : line (C.K j) Q = -sign k * offset μ φ * p) (d : Q.2.2 = p * thickness μ) :
    E.f P = (rear A C i j rev E B p).f Q ↔ A.E.f P = C.E.f Q :=
  (outer z).trans (changed g.joint g.paired g.old a p Q s d).symm

theorem rest (p : ℝ) : rear A C i j rev A.E C.E p = C.E := by
  apply Blade.Joint.placement_eq
  intro Q
  change A.E.f (tip A i (xor rev false) p) + (C.E.f Q - C.E.f (tip C j false p)) = _
  rw [Joint.match_tip g.joint g.paired g.old]
  abel

theorem edge (a : aligned A C i j rev F B) (z : biased E F) (f : Bool) (p : ℝ) :
    E.f (tip A i (xor rev f) p) = (rear A C i j rev E B p).f (tip C j f p) :=
  (outer z).mpr (changed_seam g.joint g.paired g.old a f p)

theorem clearance
    (m : Turns F B (A.K i) (C.K j) k ψ)
    (h : Valid (offset μ φ) (thickness μ) ψ)
    (l : plane k (A.K i) P = root (offset μ φ) (thickness μ) (sign k*a) r)
    (v : plane k (C.K j) Q = root (offset μ φ) (thickness μ) (sign k*b) s)
    (w : 0 ≤ r) (u : 0 ≤ s)
    (e : F.f P = (rear A C i j rev F B b).f Q) :
    a = b ∧ r = 0 ∧ s = 0 := by
  obtain ⟨_,_,x,y⟩ := g.paired false
  have X := Joint.trip A i (xor rev false) b x
  have Y := Joint.trip C j false b y
  obtain ⟨k',l',m'⟩ := meets m h e X.sectionAt Y.sectionAt l v w u
  exact ⟨mul_left_cancel₀ (by cases k <;> norm_num [sign] : sign k ≠ 0) k',l',m'⟩

theorem contact (a' : aligned A C i j rev F B)
    (m : Turns F B (A.K i) (C.K j) k ψ)
    (h : Valid (offset μ φ) (thickness μ) ψ)
    (l : plane k (A.K i) P = root (offset μ φ) (thickness μ) (sign k*a) r)
    (v : plane k (C.K j) Q = root (offset μ φ) (thickness μ) (sign k*b) s)
    (w : 0 ≤ r) (u : 0 ≤ s)
    (e : F.f P = (rear A C i j rev F B b).f Q) :
    a = b ∧ A.E.f P = C.E.f Q := by
  obtain ⟨c,_,y⟩ := g.clearance m h l v w u e
  obtain ⟨x,z⟩ := Prod.mk.inj v
  refine ⟨c,(g.replay a' same ?_ ?_).mp e⟩
  · linarith only [x,y]
  apply mul_left_cancel₀ (show sign k ≠ 0 by cases k <;> norm_num [sign])
  exact z.trans (by ring)

#print axioms edge
#print axioms contact
end Arm
end TriangleTree.Book.Jacket.HingeTurn
