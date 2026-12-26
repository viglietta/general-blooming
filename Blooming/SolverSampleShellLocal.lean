import SolverSampleShellSlot
import SolverSampleShellSame
import SolverSampleShellMixed

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

variable {m n : Slot ι} {B : Option ι}

def Holds (L : ι → Side) (B : Option ι) (μ t : ℝ) (m n : Slot ι) :=
  ∃ c > 0, ∀ P Q τ, Part L B μ P m → Part L B μ Q n →
    τ ∈ Set.Ico (0:ℝ) 1 →
    c * weight P m * (1-τ) ≤ dist (trace L t P m τ) (trace L t Q n τ)

theorem Holds.fixed (F : Panel L μ) (w : 0 < t)
    (p : Part L B μ P (some (b,i))) : Holds L B μ t (some (b,i)) none := by
  have a := p.pos F.small.1
  rcases B with _|j
  · refine ⟨_,base_pos a w,?_⟩
    rintro X Y σ h (⟨q,z⟩|⟨k,e,_⟩) v
    · exact base h.1 q z a w ⟨v.1,v.2.le⟩
    cases e
  obtain ⟨g,rfl,k⟩ := p.2.2 j rfl
  have x : 0 < (wall false (L j)).shift := lt_of_lt_of_le a k
  refine ⟨_,lt_min (base_pos a w) (single_pos F g a x w),?_⟩
  intro X Y σ h n v
  have le {c d : ℝ} (l : c ≤ d) :
      c * weight X (some (false,i)) * (1-σ) ≤ d * weight X (some (false,i)) * (1-σ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l h.nonneg)
      (sub_nonneg.mpr v.2.le)

  rcases n with ⟨q,z⟩|⟨l,e,q⟩
  · exact (le (min_le_left _ _)).trans (base h.1 q z a w ⟨v.1,v.2.le⟩)
  cases e
  exact (le (min_le_right _ _)).trans (bridge F g h.1 q a k w v)

theorem Part.upper (p : Part L B μ P m) : weight P m ≤ 1 := by
  rcases m with _|⟨b,i⟩
  · exact zero_le_one
  exact (cross_cell b p.cell).1.2

theorem Holds.weaken {d : ℝ} (z : 0 < d)
    (f : ∀ X Y σ, Part L B μ X m → Part L B μ Y n →
      σ ∈ Set.Ico (0:ℝ) 1 → d * (1-σ) ≤ dist (trace L t X m σ) (trace L t Y n σ)) :
    Holds L B μ t m n := by
  refine ⟨d,z,fun X Y σ h k v => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right z.le h.upper)
    (sub_nonneg.mpr v.2.le)) (f X Y σ h k v)

theorem holds (F : Panel L μ) (w : 0 < t) (p : Part L B μ P m)
    (q : Part L B μ Q n) (e : m ≠ n) : Holds L B μ t m n := by
  rcases m with _|⟨b,i⟩
  · exact ⟨1,one_pos,fun _ _ _ _ _ _ => by simp [weight]⟩
  rcases n with _|⟨b',j⟩
  · exact Holds.fixed F w p
  have a := p.pos F.small.1
  have d := q.pos F.small.1
  by_cases z : b = b'
  · subst b'
    have g : i ≠ j := by rintro rfl; contradiction
    exact ⟨_,single_pos F g a d w,fun _ _ _ h k v => moving F g h.1 k.1 a d w v⟩

  cases b <;> cases b' <;> try contradiction
  · have y : (L j).shift < 0 := neg_pos.mp d
    refine Holds.weaken (mixed_pos (I:=L i) w (y.trans a)) ?_
    exact fun _ _ _ h k v => mixed h.1 k.1 w a y ⟨v.1,v.2.le⟩
  have y : (L i).shift < 0 := neg_pos.mp a
  refine Holds.weaken (mixed_pos (I:=L j) w (y.trans d)) ?_
  intro X Y σ h k v
  rw [dist_comm]
  exact mixed k.1 h.1 w d y ⟨v.1,v.2.le⟩

#print axioms holds
end TriangleTree.Book.Jacket
