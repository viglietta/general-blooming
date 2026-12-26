import SolverBookHingeLip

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

namespace Arm
variable (g : Arm A C i j k rev φ)
include g

theorem cost
    (a' : aligned A C i j rev F B)
    (m : Turns F B (A.K i) (C.K j) k ψ)
    (h : Strong μ φ ψ) (q : Height Q b (thickness μ))
    (l : 0 ≤ gate (A.K i) (thickness μ) P)
    (v : 0 ≤ gate (C.K j) (thickness μ) Q) :
    dist (A.E.f P) (C.E.f Q) * thickness μ ≤
      38*dist (F.f P) ((rear A C i j rev F B b).f Q) := by
  let L := rear A C i j rev F B b
  obtain ⟨s,u,y⟩ := take_ray g.joint.leaf q A.positive v
  obtain ⟨_,_,x₁,y₁⟩ := g.paired false
  obtain ⟨Z,e⟩ := F.onto (L.f Q)
  have p := shifted_section m e (Joint.trip A i (xor rev false) b x₁).sectionAt
    (Joint.trip C j false b y₁).sectionAt y
  have j' := beam g.joint.angle h g.joint.root u l p F
  rw [e] at j'
  have r := restore_metric (P:=P) (J:=C.K j) (Q:=Q) A.E C.E F L
    (fun X t => (g.replay (P:=X) (Q:=foot (C.K j) s Q) a' same (project y) q).mp t) u
  change _ ≤ 38 * dist (F.f P) (L.f Q)
  linarith only [mul_le_mul_of_nonneg_right r A.positive.le,j',
    mul_le_of_le_one_right (show 0 ≤ dist (F.f P) (L.f Q) from dist_nonneg)
      (reserve g.joint.angle).1]

end Arm

variable {T : ℝ} {L : ℝ → Placement}

theorem distinct_height (u : x = 0 ∨ x = 1) (v : y = 0 ∨ y = 1) (z : x ≠ y)
    (w : t/2 ≤ T) (r : (source F P).2.2 = x*T) (s : (source F Q).2.2 = y*T) :
    t ≤ 4*dist P Q := by
  have a := (coords_le (source F P) (source F Q)).2.2
  have b := closer F (source F P) (source F Q)
  rw [source_spec,source_spec] at b
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    first | contradiction | linarith only [w,r,s,(abs_le.mp a).1,(abs_le.mp a).2,b]

theorem flat_metric (w : ∀ p, biased (L p) F)
    (b : ℝ) :
    dist ((L b).f P) ((shuttle (L b) B X Y).f Q) =
      dist (F.f P) ((shuttle F B X Y).f Q) := by
  rw [dist_eq_norm,dist_eq_norm]
  congr 1
  change (L b).f P - ((L b).f X + (B.f Q-B.f Y)) =
     F.f P - (F.f X + (B.f Q-B.f Y))
  rw [← sub_sub,w b,← sub_sub]

def Cost (μ : ℝ) (X Y P Q : Point) :=
  thickness μ ≤ 4*dist P Q ∨ SaddleShell.radius μ ≤ dist P Q ∨
    dist X Y * thickness μ ≤ 38*dist P Q

theorem Cost.symm (g : Cost μ X Y P Q) : Cost μ Y X Q P := by
  rw [Cost,dist_comm Q P,dist_comm Y X]
  exact g

theorem self_cost (w : thickness μ ≤ 1) (E G : Placement) (P Q : Point) :
    Cost μ (E.f P) (E.f Q) (G.f P) (G.f Q) := by
  right; right
  exact (mul_le_of_le_one_right dist_nonneg w).trans ((distortion E G P Q).trans
    (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg))

theorem same_cost (u : x = 0 ∨ x = 1) (v : y = 0 ∨ y = 1)
    (w : thickness μ ≤ 1) (l : Layers F L (thickness μ) T)
    (a : thickness μ/2 ≤ T) (p : Height P x (thickness μ)) (q : Height Q y (thickness μ))
    (E : Placement) :
    Cost μ (E.f P) (E.f Q) ((L x).f P) ((L y).f Q) := by
  rcases eq_or_ne x y with e|e
  · subst y
    exact self_cost w E (L x) P Q
  exact .inl (distinct_height u v e a (l x P p) (l y Q q))

#print axioms Arm.cost
#print axioms same_cost
end TriangleTree.Book.Jacket.HingeTurn
