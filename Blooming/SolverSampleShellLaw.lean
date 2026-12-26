import SolverSampleShellTorque

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

variable {n : ℕ} {C : Profile n μ} {B : Option (Fin (n+1))}
  {l r : Slot (Fin (n+1))} {i j : Fin (n+1)}

theorem single (z : Sized C R) (e : i ≠ j)
    (a : μ^10*μ/3 < (wall b (C.K i)).shift)
    (d : 0 < (wall b (C.K j)).shift) :
    2*force μ R ≤ singleRate b (C.K i) (C.K j) (thickness μ) :=
  both C.F.small R a d (cap C.F i) (cap C.F j) (angle_min z e)

theorem local_force (z : Sized C R)
    (p : Part C.K B μ P l) (q : Part C.K B μ Q r)
    (e : l ≠ r) (v : τ ∈ Set.Ico (0:ℝ) 1) :
    2*force μ R * weight P l * (1-τ) ≤
      dist (trace C.K (thickness μ) P l τ) (trace C.K (thickness μ) Q r τ) := by
  have w := C.positive
  have u := C.F.small
  have h : τ ∈ Set.Icc (0:ℝ) 1 := ⟨v.1,v.2.le⟩
  have m {d : ℝ} (a : 2*force μ R ≤ d) :
      2*force μ R * weight P l * (1-τ) ≤ d * weight P l * (1-τ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a p.nonneg) (sub_nonneg.mpr h.2)
  have k {d : ℝ} (a : 2*force μ R ≤ d) :
      2*force μ R * weight P l * (1-τ) ≤ d * (1-τ) := by
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (mul_nonneg (by norm_num) (force_pos u R).le) p.upper).trans a)
      (sub_nonneg.mpr h.2)
  rcases l with _|⟨b,i⟩
  · simp [weight]
  have a := p.pos u.1
  rcases r with _|⟨b',j⟩
  · rcases q with ⟨x,y⟩|⟨j,j',y⟩
    · exact (m (basic u R p.2.1)).trans (base p.1 x y a w h)
    obtain ⟨g,rfl,s⟩ := p.2.2 j j'
    have t : 0 < (wall false (C.K j)).shift := a.trans_le s
    exact (m (single z g p.2.1 t)).trans (bridge C.F g p.1 y a s w v)
  have d := q.pos u.1
  by_cases t : b = b'
  · subst b'
    have g : i ≠ j := by rintro rfl; contradiction
    exact (m (single z g p.2.1 d)).trans (moving C.F g p.1 q.1 a d w v)
  cases b <;> cases b' <;> try contradiction
  · have y : (C.K j).shift < 0 := neg_pos.mp d
    exact (k (mixed_bound (I:=C.K i) u R p.2.1 y
      (cap (b:=false) C.F i) (cap (b:=true) C.F j))).trans (mixed p.1 q.1 w a y h)
  have y : (C.K i).shift < 0 := neg_pos.mp a
  rw [dist_comm]
  exact (k (mixed_bound (I:=C.K j) u R q.2.1 y
    (cap (b:=false) C.F j) (cap (b:=true) C.F i))).trans (mixed q.1 p.1 w d y h)

#print axioms local_force
end Gauge
end TriangleTree.Book.Jacket
