import SolverFanBallLayout
import SolverFanBallRoof

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Layout
variable {ι : Type} [Fintype ι] {n : ℕ} (D : Layout ι n) {μ : ℝ}
    (M : Profile n μ) {p : Point} {i : ι} {j : Fin (n+1)} {u z : ℝ}

omit [Fintype ι] in
theorem turn (j k : Fin (n+1)) (u v z : ℝ) (a : u ∈ UnitRange) (b : v ∈ UnitRange) :
    (D.root M).edge j u z = (D.root M).edge k v z ↔ LeafRef.Cyclic j k u v := by
  rw [root,Block.chart_edge]
  exact D.cyclic j k u v z a b

theorem free_height (c : D.free j) (a : u ∈ UnitRange) :
    D.H.roof ((D.root M).edge j u z).1 = ((D.root M).edge j u z).2.1 := by
  have ne : D.shift j ≠ 0 := by
    rw [← show D.shift (D.atSide none) = 0 from D.zero]
    exact D.shift.injective.ne (c none).symm
  have h : ((D.root M).edge j u z).2.1 = 1 := by
    rw [root_edge,Square.edge,ite_eq_right ne]
  rw [h]
  refine le_antisymm (le_of_not_gt fun hi => ?_) (D.H.roof_ge _)
  obtain ⟨i,l,r⟩ := D.H.roof_high hi
  obtain ⟨v,b,e⟩ := LeafRef.attach_onto D.H i ⟨l.le,r.le⟩ z
  have f : v ≠ 0 ∧ v ≠ 1 := by
    have eq := congrArg Prod.fst e
    simp only [Ports.attach] at eq
    constructor
    · rintro rfl
      simp at eq
      exact l.ne eq
    rintro rfl
    simp at eq
    exact r.ne eq.symm
  have m : (D.root M).edge (D.atSide (some i)) v z = (D.root M).edge j u z := by
    rw [port,e]
    have k : ((D.root M).edge j u z).2.2 = z := by
      rw [root,Block.chart_edge]
      exact D.rim.depth _ _ _
    exact Prod.ext rfl (Prod.ext h.symm k.symm)
  rcases (D.turn M _ _ _ _ _ b a).mp m with ⟨w,_⟩|⟨_,w,_⟩|⟨_,w,_⟩
  · exact c _ w
  · exact f.2 w
  exact f.1 w

theorem closed_port (a : u ∈ UnitRange) (k : z ∈ UnitRange)
    (e : D.H.roof (D.H.attach i u z).1 = 1) :
    ∃ j, D.free j ∧ D.H.attach i u z ∈ Block.band (D.root M) j := by
  have f : u = 0 ∨ u = 1 := by
    by_contra! v
    have l := lt_of_le_of_ne a.1 v.1.symm
    have r := lt_of_le_of_ne a.2 v.2
    have q := D.H.length i
    have p : 0 < D.H.tent i (D.H.attach i u z).1 := by
      rw [Ports.tent_pos]
      simp only [Ports.attach]
      constructor <;> nlinarith only [mul_pos l (sub_pos.mpr q),
        mul_pos (sub_pos.mpr r) (sub_pos.mpr q)]
    rw [D.H.roof_on_port (LeafRef.attached _ _ a)] at e
    linarith
  let s := D.atSide (some i)
  rw [← D.port M]
  rcases f with rfl|rfl
  · refine ⟨s-1,fun x w => D.gap x (some i) ?_,1,⟨zero_le_one,le_rfl⟩,z,k,?_⟩
    · rw [w,sub_add_cancel]
    exact (D.turn M _ _ _ _ _ a ⟨zero_le_one,le_rfl⟩).mpr
      (.inr (.inr ⟨(sub_add_cancel s 1).symm,rfl,rfl⟩))
  refine ⟨s+1,fun x w => D.gap (some i) x w.symm,0,⟨le_rfl,zero_le_one⟩,z,k,?_⟩
  exact (D.turn M _ _ _ _ _ a ⟨le_rfl,zero_le_one⟩).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩))

#print axioms closed_port
#print axioms free_height
end Layout
end TriangleTree.Book.Jacket
