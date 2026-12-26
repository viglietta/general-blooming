import SolverFanMeshShift
import SolverFanMeshPrivate

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point volume)
open Book.Spine (size area edge radial sq_ge wedge ip)
open scoped Classical
set_option maxHeartbeats 300000
variable {α : Type} {q : α → Point} {i j k : α}

theorem Marks.outside (M : Marks α) (i j k : α) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_contra no
  have vanishes (x : α) : (M.t x-M.t i)*(M.t x-M.t j)*(M.t x-M.t k) = 0 := by
    by_cases a : x = i
    · simp [a]
    by_cases b : x = j
    · simp [b]
    by_cases c : x = k
    · simp [c]
    exact (no ⟨x,a,b,c⟩).elim
  have a := vanishes M.a
  have b := vanishes M.b
  have c := vanishes M.c
  have d := vanishes M.d
  rw [M.first] at a
  rw [M.second] at b
  rw [M.third] at c
  rw [M.fourth] at d
  linarith only [a,b,c,d]

theorem General.proper (h : General q) (M : Marks α)
    (a : j ≠ i) (b : k ≠ i) (c : k ≠ j) :
    0 < size ⟨q k,q j,q i⟩ := by
  obtain ⟨l,x,y,z⟩ := M.outside i j k
  have test : volume (q j-q i) (q k-q i) (q l-q i) ≠ 0 :=
    h (i,j,k,l) ⟨a,b,x,c,y,z⟩
  let W := wedge (q j-q i) (q k-q i)
  let V := q l-q i
  have e : ip W V ≠ 0 := by
    rw [show ip W V = volume (q j-q i) (q k-q i) (q l-q i) by
      unfold W V ip wedge volume; ring]
    exact test
  have u : 0 ≤ area W V := sq_ge _
  rw [Book.Spine.lagrange] at u
  exact pos_of_mul_pos_left ((sq_pos_of_ne_zero e).trans_le (sub_nonneg.mp u)) (sq_ge _)

theorem General.one_to_one (h : General q) (M : Marks α) : Function.Injective q := by
  intro i j e
  by_contra no
  obtain ⟨k,a,b,_⟩ := M.outside i j j
  have v := h.proper M (Ne.symm no) a b
  rw [e] at v
  simp [size,area,edge,Book.Spine.sq,ip,wedge] at v

#print axioms General.proper
#print axioms General.one_to_one
end TriangleTree.Deform
