import SolverFanBallLayout
import SolverSampleLayout

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Clear.Order.Layout (upper limits)
namespace Layout
variable {ι : Type} {n : ℕ} (d : SaddleKin.Side) (e : ι ≃ Fin n)

def locate : Option ι → Fin (2*n+3+1)
  | none => ⟨upper d n,by have := limits d n; omega⟩
  | some i => ⟨2*(e i).val,by omega⟩

theorem location (i : Option ι) : (locate d e i).val ≤ 2*n+1 := by
  cases i <;> simp only [locate] <;> have := limits d n <;> omega

theorem ordered : Function.Injective (locate d e) := by
  have := limits d n
  rintro (_|i) (_|j) h
  · rfl
  all_goals have v := congrArg Fin.val h
  all_goals simp only [locate] at v
  · omega
  · omega
  exact congrArg some (e.injective (Fin.ext (by omega)))

theorem spaced (i j : Option ι) : locate d e i + 1 ≠ locate d e j := by
  intro h
  have u := location d e i
  have v := congrArg Fin.val h
  have ne : locate d e i ≠ Fin.last (2*n+3) := by
    intro k
    rw [k,Fin.val_last] at u
    omega
  rw [Fin.val_add_one,ite_eq_right ne] at v
  have := limits d n
  cases i <;> cases j <;> simp only [locate] at v <;> omega

def support : Layout ι (2*n+3) :=
  ⟨locate d e,ordered d e,spaced d e,by omega⟩

theorem free_iff (i : Fin (2*n+3+1)) :
    (support d e).free i ↔ i.val ≠ upper d n ∧ (i.val < 2*n → i.val % 2 = 1) := by
  constructor
  · intro h
    refine ⟨fun t => h none (Fin.ext t.symm),?_⟩
    intro k
    by_contra v
    let j : Fin n := ⟨i.val/2,by omega⟩
    apply h (some (e.symm j))
    apply Fin.ext
    change 2*(e (e.symm j)).val = i.val
    rw [e.apply_symm_apply]
    dsimp [j]
    omega
  rintro ⟨u,v⟩ (_|j) w
  · exact u (congrArg Fin.val w.symm)
  have k : i.val = 2*(e j).val := congrArg Fin.val w.symm
  omega

#print axioms support
#print axioms free_iff
end Layout
end TriangleTree.Book.Jacket
