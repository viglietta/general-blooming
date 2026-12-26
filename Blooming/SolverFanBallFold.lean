import SolverFanBallAtlas

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fold
def outer : Set Point :=
  {p | p ∈ box3 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.2 = 0 ∨ p.2.2 = 1)}

def lift (d : Bool) (p : Point) : Point :=
  if d then (1-p.1,1-p.2.1/2,p.2.2) else (p.1,p.2.1/2,p.2.2)

def localize (d : Bool) (p : Point) : Point :=
  if d then (1-p.1,2-2*p.2.1,p.2.2) else (p.1,2*p.2.1,p.2.2)

def half (d : Bool) := lift d '' box3

theorem lift_cont (d : Bool) : Continuous (lift d) := by
  unfold lift; cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
theorem local_cont (d : Bool) : Continuous (localize d) := by
  unfold localize; cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
theorem closed (d : Bool) : IsClosed (half d) := (box3_compact.image (lift_cont d)).isClosed

theorem back (d : Bool) (p : Point) : localize d (lift d p) = p := by
  cases d <;> ext <;> simp [localize,lift] <;> ring
theorem forth (d : Bool) (p : Point) : lift d (localize d p) = p := by
  cases d <;> ext <;> simp [localize,lift]
  ring

theorem mem {d : Bool} {p : Point} : p ∈ half d ↔ localize d p ∈ box3 := by
  constructor
  · rintro ⟨q,h,rfl⟩
    rwa [back]
  exact fun h => ⟨_,h,forth _ _⟩

theorem inside (d : Bool) {p : Point} (h : p ∈ box3) : lift d p ∈ box3 := by
  rcases h with ⟨⟨a,b⟩,⟨c,e⟩,g⟩
  cases d <;> simp only [lift,ite_true,Bool.false_eq_true,ite_false] <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,g⟩

theorem cover : box3 = ⋃ d, half d := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,e⟩,g⟩
    rcases le_total (2*p.2.1) 1 with l|l
    · exact ⟨false,mem.mpr ⟨⟨a,b⟩,⟨by change 0 ≤ 2*p.2.1; linarith,l⟩,g⟩⟩
    refine ⟨true,mem.mpr ?_⟩
    simp only [localize,ite_true]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,g⟩
  rintro ⟨d,q,h,rfl⟩
  exact inside _ h

theorem skin (d : Bool) {p : Point} (h : p ∈ box3) :
    lift d p ∈ boxSurface ↔ p ∈ outer := by
  have v := inside d h
  simp only [boxSurface,outer,Set.mem_ofPred_eq,h,v,true_and]
  have u := h.2.1.2
  cases d <;> simp [lift] <;> grind

theorem border (d : Bool) : half d ∩ boxSurface = lift d '' outer := by
  ext p
  constructor
  · rintro ⟨⟨q,h,rfl⟩,k⟩
    exact ⟨q,(skin d h).mp k,rfl⟩
  rintro ⟨q,h,rfl⟩
  exact ⟨⟨q,h.1,rfl⟩,(skin d h.1).mpr h⟩

#print axioms border
end Fold
end TriangleTree.Book.Jacket
