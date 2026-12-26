import IntegerTriangleFlipGap
import SolverFanBallMass

noncomputable section
namespace SaddleMount.TrianglePair.Flip
open TriangleTree.Deform SaddleShell
open scoped Classical
set_option maxHeartbeats 310000
variable {α β : Type} [Fintype α] [Fintype β]

structure Cross (a b c d : α) (p : α → Point) where
  s : ℝ
  t : ℝ
  left : 0 < s
  right : 0 < t
  full : s + t = 1
  meet : s • p a + t • p c = s • p b + t • p d

variable {a b c d : α} {p : α → Point} (m : Cross a b c d p)

def Cross.reverse : Cross b a d c p := ⟨m.s,m.t,m.left,m.right,m.full,m.meet.symm⟩

def atom (x : α) (v : ℝ) (i : α) := if i = x then v else 0

def Cross.square : Quad α :=
  ⟨a,b,c,d,m.s,m.t,m.s,m.t,fun i => atom a (-m.s) i + atom b m.s i +
   atom c (-m.t) i + atom d m.t i⟩

theorem charge (x : α) (v : ℝ) : total (atom x v) = v := by simp [atom,total]

theorem weight (x : α) (v : ℝ) : place p (atom x v) = v • p x := by
  simp [atom,place,ite_smul]

theorem Cross.balance : total m.square.w = 0 := by
  simp only [square,total,Finset.sum_add_distrib]
  change total (atom a (-m.s)) + total (atom b m.s) + total (atom c (-m.t)) +
      total (atom d m.t) = 0
  simp [charge]

theorem Cross.planar : place p m.square.w = 0 := by
  simp only [square,place,add_smul,Finset.sum_add_distrib]
  change place p (atom a (-m.s)) + place p (atom b m.s) + place p (atom c (-m.t)) +
      place p (atom d m.t) = 0
  rw [weight,weight,weight,weight,neg_smul,neg_smul]
  calc
    _ = (m.s • p b + m.t • p d) - (m.s • p a + m.t • p c) := by abel
    _ = 0 := by rw [m.meet,sub_self]

theorem Cross.valid {R : ℝ} (bound : 1/m.s + 1/m.t ≤ R)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    m.square.Legal p R := by
  have x : m.square.w a = -m.s := by simp [square,atom,ab,ac,ad]
  have y : m.square.w b = m.s := by simp [square,atom,ab.symm,bc,bd]
  have z : m.square.w c = -m.t := by simp [square,atom,ac.symm,bc.symm,cd]
  have t : m.square.w d = m.t := by simp [square,atom,ad.symm,bd.symm,cd.symm]
  have out (i) (h : i ∉ m.square.support) : m.square.w i = 0 := by
    simp only [Quad.support,square,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
    simp [square,atom,h]
  have s₀ := m.left
  have t₀ := m.right
  have left : 1 ≤ R * m.s := (div_le_iff₀ s₀).mp
    (le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1/m.t)) bound)
  have right : 1 ≤ R * m.t := (div_le_iff₀ t₀).mp
    (le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1/m.s)) bound)
  refine ⟨s₀,t₀,s₀,t₀,left,right,x,y,z,t,out,?_,m.balance,m.planar⟩
  intro i
  by_cases h : i ∈ m.square.support
  · simp only [Quad.support,square,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [x,abs_neg,abs_of_pos s₀]; linarith only [m.full,t₀]
    · rw [y,abs_of_pos s₀]; linarith only [m.full,t₀]
    · rw [z,abs_neg,abs_of_pos t₀]; linarith only [m.full,s₀]
    rw [t,abs_of_pos t₀]; linarith only [m.full,s₀]
  rw [out _ h,abs_zero]
  exact zero_le_one

theorem Transfer.submesh {f : β → Quad α} {R : ℝ} {K H : Set (Set α)}
    (h : Transfer f p R K H) : mesh H p ⊆ mesh K p := by
  rintro _ ⟨u,w,e,rfl⟩
  obtain ⟨v,m,z,t,_⟩ := h.lift w
  exact ⟨v,m,z.trans e,t⟩

#print axioms Cross.valid
#print axioms Transfer.submesh
end SaddleMount.TrianglePair.Flip
end
