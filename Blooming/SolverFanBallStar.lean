import SolverFanBallAtlas
import ShellReferenceOutline

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

variable {ι : Type} {H : Ports ι} {p q : Point}
    {x z : ℝ} {i j : ι}

def attachment (H : Ports ι) (i : ι) :=
  {p : Point | ∃ x ∈ UnitRange, ∃ z ∈ UnitRange, p = H.attach i x z}

theorem attached (H : Ports ι) (i : ι) :
    H.block none ∩ H.block (some i) = attachment H i := by
  ext p
  constructor
  · rintro ⟨a,b⟩
    have h := (H.seam b).mp a
    obtain ⟨u,k,e⟩ := LeafRef.attach_onto H i b.1 p.2.2
    exact ⟨u,k,p.2.2,b.2.2,by rw [e,← h]⟩
  rintro ⟨u,k,z,v,rfl⟩
  have b : H.attach i u z ∈ H.block (some i) :=
    ⟨LeafRef.attached H i k,⟨le_rfl,le_add_of_nonneg_right (H.tent_nonneg _ _)⟩,v⟩
  exact ⟨(H.seam b).mpr rfl,b⟩

structure Star (H : Ports ι) where
  f : Option ι → Point → Point
  cont : ∀ i, ContinuousOn (f i) (H.block i)
  inj : ∀ i, InjOn (f i) (H.block i)
  matchAt : ∀ i x z, x ∈ UnitRange → z ∈ UnitRange →
    f none (H.attach i x z) = f (some i) (H.attach i x z)
  only : ∀ i, f none '' H.block none ∩ f (some i) '' H.block (some i) ⊆
    f none '' attachment H i
  separate : ∀ i j, i ≠ j → Disjoint (f (some i) '' H.block (some i))
    (f (some j) '' H.block (some j))

namespace Star
variable (A : Star H)

theorem on_joint (h : p ∈ H.block none) (v : p ∈ H.block (some i)) :
    A.f none p = A.f (some i) p := by
  have m := (attached H i).subset (show p ∈ H.block none ∩ H.block (some i) from ⟨h,v⟩)
  obtain ⟨u,k,s,o,rfl⟩ := m
  exact A.matchAt i u s k o

theorem joint (h : p ∈ H.block none) (v : q ∈ H.block (some i)) :
    A.f none p = A.f (some i) q ↔ p = q := by
  constructor
  · intro e
    obtain ⟨w,k,b⟩ := A.only i ⟨⟨p,h,rfl⟩,⟨q,v,e.symm⟩⟩
    rw [← attached] at k
    exact (A.inj none h k.1 b.symm).trans
      (A.inj (some i) k.2 v ((A.on_joint k.1 k.2).symm.trans (b.trans e)))
  rintro rfl
  exact A.on_joint h v

def atlas [Fintype ι] : Atlas (Option ι) H.body where
  dom := H.block
  piece := A.f
  closed := H.closed_block
  cover := H.cover
  regular := A.cont
  exact_contact := by
    rintro (_|i) (_|j) p q h k
    · exact ⟨A.inj none h k,congrArg _⟩
    · exact A.joint h k
    · exact eq_comm.trans ((A.joint k h).trans eq_comm)
    by_cases e : i = j
    · subst j
      exact ⟨A.inj _ h k,congrArg _⟩
    exact iff_of_false
      (fun v => disjoint_left.mp (A.separate i j e) ⟨p,h,rfl⟩ ⟨q,k,v.symm⟩)
      (fun v => e (H.unique_port (x:=p.1) h.1 (v.symm ▸ k.1)))

#print axioms atlas
end Star
end TriangleTree.Book.Jacket
