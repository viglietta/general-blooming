import SolverFanBallStar
import SolverFanBallSurface
import SolverFanBallJoin

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] {H : Ports ι} {p : Point}

def exterior (H : Ports ι) : Set Point :=
  {p | p ∈ H.body ∧ (p.2.1 = H.roof p.1 ∨ p.2.2 = 0 ∨ p.2.2 = 1)}

def exposed (H : Ports ι) (i : Option ι) := H.block i ∩ exterior H

theorem roof_image (H : Ports ι) : H.warp '' Exchange.surface = exterior H := by
  ext p
  constructor
  · rintro ⟨q,⟨u,v⟩,rfl⟩
    refine ⟨H.warp_box.subset ⟨q,u,rfl⟩,?_⟩
    rcases v with e|e
    · exact .inl (by simp [Ports.warp,e])
    exact .inr e
  rintro ⟨h,e⟩
  obtain ⟨q,u,rfl⟩ := H.warp_box.symm.subset h
  refine ⟨q,⟨u,?_⟩,rfl⟩
  rcases e with a|a
  · exact .inl (mul_right_cancel₀ (H.roof_pos q.1).ne'
      ((show q.2.1*H.roof q.1 = H.roof q.1 from a).trans (one_mul _).symm))
  exact .inr a

theorem arc_fixed (H : Ports ι) (x z : ℝ) :
    H.warp (Square.arc (3*x) z) = Square.arc (3*x) z := by
  have z0 : H.roof 0 = 1 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (H.roof_ge _)
    obtain ⟨i,a,_⟩ := H.roof_high h
    exact (H.left i).asymm a
  have z1 : H.roof 1 = 1 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (H.roof_ge _)
    obtain ⟨i,_,a⟩ := H.roof_high h
    exact (H.right i).asymm a
  unfold Square.arc
  split_ifs <;> simp [Ports.warp,z0,z1]

def Star.page (A : Star H) : PageMap where
  solid := ⋃ i, A.f i '' H.block i
  skin := ⋃ i, A.f i '' exposed H i
  seam x z := A.f none (Square.arc (3*x) z)
  f := A.atlas.fit ∘ H.warp ∘ Exchange.map
  cont := A.atlas.cont.comp (H.warp_continuous.comp_continuousOn Exchange.cont)
    (fun p h => H.warp_box.subset ⟨_,Exchange.in_box h,rfl⟩)
  inj := by
    intro p a q b e
    have h := A.atlas.inj
      (H.warp_box.subset ⟨_,Exchange.in_box a,rfl⟩)
      (H.warp_box.subset ⟨_,Exchange.in_box b,rfl⟩) e
    exact Exchange.inj a b (H.warp_injective h)
  full := by
    rw [image_comp,image_comp,Exchange.onto,H.warp_box]
    exact A.atlas.full
  sides := by
    rw [image_comp,image_comp,Exchange.image,roof_image]
    exact A.atlas.trace (fun _ h => h.1) (fun _ => rfl)
  spine x z u k := by
    simp only [Function.comp_apply,Exchange.upper u k,arc_fixed]
    exact A.atlas.at_dom (i:=none) (Exchange.arc_outer u k).1

#print axioms Star.page
end TriangleTree.Book.Jacket
